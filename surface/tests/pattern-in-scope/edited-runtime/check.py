#!/usr/bin/env python3
"""Prospective actual edited-wrapper runtime. UNRUN; Root approval required."""
import argparse
from copy import deepcopy
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import stat
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
HERE = 'surface/tests/pattern-in-scope/'
PUBLIC = HERE+'edited-runtime/check.py'
TOOL_APPROVAL = HERE+'edited-runtime/tool-approval.json'
CONTRACT = '4c9740a55fcc2cd2bd5e8386cb77e5bf874c40c9'
PRODUCTS = '135be64cfcb4a48e05bc8c33f29bb702e427ffe5'
PRODUCT_PATH = HERE+'normal-products/check.py'
COMPILER_REVIEW = '8bb6368d709e6fd105ee9a0f94bb45c848e78d5f'
COMPILER_BLOB = 'bc4c22070f4c73e18ebdb71f4bcdf3065794b47b'
COMPILER_TREE = 'b45e74da4c5e3a9efa9644350e78401b07ee496a'
TOOLS_PATH = HERE+'normal-tools/check.py'
TOOLS_BLOB = '10506568ced51d3c4e391a47ac9725fafd648855'
TOOL_HELPERS = ['surface/tests/count-iteration/bytes/normal-tools/normal_tools.py',
    'surface/authoring/bytes/record-filter/qualify.py', 'surface/tests/resources/count-iteration/runtime.py']


def need(value,message):
    if not value: raise ValueError(message)


def blob(raw): return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def pin(value):
    need(type(value) is str and len(value) == 40 and all(c in '0123456789abcdef' for c in value),'full immutable identity required')
    return value


def git(*args):
    need(args and args[0] in ('show','rev-parse','ls-tree','diff'),'immutable Git reads only')
    done = subprocess.run(['git',*args],cwd=ROOT,capture_output=True,timeout=60)
    need(done.returncode == 0 and not done.stderr,'immutable source read failed'); return done.stdout


def load(path,revision,name):
    raw = git('show',pin(revision)+':'+path); actual = ROOT/path
    need(actual.resolve() == actual and actual.read_bytes() == raw and name not in sys.modules,'unapproved/reused helper')
    module = importlib.util.module_from_spec(importlib.util.spec_from_file_location(name,actual)); sys.modules[name] = module
    exec(compile(raw,str(actual),'exec',dont_inherit=True,optimize=0),module.__dict__); return module


def tool_plan():
    result = []
    for engine in ('interpreted','compiled'):
        for phase in ('before','after'):
            if phase == 'after': result.append(dict(label=engine+'-apply',expected_exit=0))
            result.extend(dict(label=engine+'-'+phase+'-'+suffix,expected_exit=0) for suffix in
                ('check','api-False','api-True','context-structured','context-source','context-auto','inspect'))
        result.extend(dict(label=engine+'-'+suffix,expected_exit=code) for suffix,code in
            [('old-before-token',2),('fresh-run-inspect',0),('nonterminal-pattern-else',2),('fresh-escape-inspect',0),
             ('body-to-EOF-escape',2),('source-stale-inspect',0),('source-LF-stale',2),('provider-stale-inspect',0),
             ('provider-context-before',0),('provider-LF-stale',2),('provider-check',0),('provider-api',0),
             ('provider-context-after',0),('provider-refreshed-inspect',0)])
    need(len(result) == 58,'fixed tool plan'); return result


def receiver_class(products,current,old):
    class Edited(products.product_class(current,old)):
        def __init__(self,args):
            super().__init__(args)  # Recorder only; no parent preflight/setup.
            self.pair = {}; self.transaction_inputs = {}; self.native_outputs = []
            self.tool_aliases = {Path(value):Path(value).resolve() for value in self.r.tools.values()}
            for key in ('fresh_execution','reuse_status','product_correspondence','snapshot_correspondence','C_correspondence'):
                self.r.data.pop(key,None)
            self.r.data.update(format='pattern-in-scope-actual-edited-runtime/1',status='preflight-edited-runtime-pending',
                phase='actual-edited-wrapper',observations=[],units=[],planned=None,actor_plan=[],
                limits='Three informed frozen after-histories on the actual compiled-engine edited pair. '
                    'No repeated CLI/editor, module values/cohort padding, new oracle/policy, sanitizer/host gate, '
                    'captured facts/basis/edit authority, Core static parity, native proof, token/performance or whole-agent claim.')
            self.r.save()

        def read_actual(self,path):
            before = old.identity(path); raw = path.read_bytes(); self.equal(old.identity(path),before,'actual input changed during read')
            need(before[-2:] == [os.getuid(),1],'actual transaction input owner/link count')
            return raw,dict(path=str(path),bytes=len(raw),blob=blob(raw),identity=before)

        def transaction_read(self,root,relative):
            need(type(relative) is str and relative and PurePosixPath(relative).as_posix() == relative and
                 not relative.startswith('/') and '..' not in PurePosixPath(relative).parts,'unsafe selected tool receipt member')
            path = root/relative; raw,fact = self.read_actual(path)
            if path in self.transaction_inputs: self.equal(self.transaction_inputs[path],fact,'selected tool input changed')
            else: self.transaction_inputs[path] = fact; self.r.identities[path] = fact['identity']
            return raw,fact

        def bind_pair(self,key,offered,relative,expected):
            self.equal(set(offered),{'relative','bytes','blob','identity'},'closed actual pair fact')
            self.equal(offered['relative'],relative,'fixed compiled transaction path')
            path = self.tools_root/relative; raw,fact = self.read_actual(path)
            self.equal(raw,expected,'actual transaction whole bytes differ from frozen literal')
            self.equal({k:fact[k] for k in ('bytes','blob','identity')},{k:offered[k] for k in ('bytes','blob','identity')},'approved actual stat8/bytes differ')
            need(stat.S_IMODE(fact['identity'][5]) == 0o640,'actual pair must retain0640')
            self.pair[path] = (raw,fact); self.r.identities[path] = fact['identity']; return path

        def pair_guard(self):
            for offered,resolved in self.tool_aliases.items():
                need(offered.resolve() == resolved,'selected executable alias changed')
            for path,(raw,fact) in self.pair.items():
                actual,value = self.read_actual(path); self.equal(value,fact,'actual edited pair stat8 changed')
                self.equal(actual,raw,'actual edited pair bytes changed')

        def admit_tools(self):
            a = self.args; approval = self.approval(a.tool_approval_git,TOOL_APPROVAL,a.tool_approval_blob)
            keys = set('schema status contract_git tools_producer tools_source_blob tools_root report handoff source provider compiler_review reason'.split())
            self.equal(set(approval),keys,'closed Root tool approval envelope')
            self.equal([approval[k] for k in ('schema','status','contract_git','tools_source_blob')],
                ['pattern-in-scope-edited-runtime-tool-approval/1','Root-approved-completed-compiled-tool-transaction',CONTRACT,TOOLS_BLOB],
                'wrong externally selected completed transaction approval')
            self.equal(approval['compiler_review'],dict(git=COMPILER_REVIEW,blob=COMPILER_BLOB),'wrong closed Source review')
            need(type(approval['reason']) is str and approval['reason'],'missing Root transaction review')
            producing = pin(approval['tools_producer']); relative = approval['tools_root']
            need(type(relative) is str and PurePosixPath(relative).parts[:2] == ('.local','object-model-research') and
                 len(PurePosixPath(relative).parts) == 3 and PurePosixPath(relative).as_posix() == relative and
                 '..' not in PurePosixPath(relative).parts,'actual original tool task path required')
            self.tools_root = ROOT/relative
            need(self.tools_root.resolve() == self.tools_root and self.tools_root.is_dir(),'missing actual original tool task')
            self.equal(git('rev-parse',producing+':'+TOOLS_PATH).decode().strip(),TOOLS_BLOB,'unreviewed actual tool receiver')
            for path in ['core','surface/compiler',*TOOL_HELPERS]:
                self.equal(git('rev-parse',producing+':'+path),git('rev-parse',a.source_revision+':'+path),'tool producer source/installation differs')
            for row in self.r.data['compiler_correspondence']['complete_review']['unchanged_inputs']:
                self.equal(self.record(producing,row['path']),row,'tool producer differs from closed input review')
            data = {}
            for key,name in [('report','report.json'),('handoff','edited-runtime-handoff.json')]:
                expected = approval[key]; self.equal(set(expected),{'relative','bytes','blob'},'closed receipt selection')
                self.equal(expected['relative'],name,'fixed receipt filename')
                raw,fact = self.transaction_read(self.tools_root,name)
                self.equal([fact['bytes'],fact['blob']],[expected['bytes'],expected['blob']],'Root-selected exact receipt')
                self.keep(self.r.out/'prerequisites'/('tools-'+name),raw.decode(),'Root-selected-completed-tool-record')
                data[key] = self.rt.decode(raw.decode())
            report,handoff = data['report'],data['handoff']; self.tool_report = report
            self.equal([report[k] for k in ('schema','status','source_revision','tool_status','runtime_executed','runtime_status','model_requests','first_failure')],
                ['pattern-in-scope-normal-tools/1','passed-pattern-in-scope-normal-tools-runtime-not-run',producing,'passed',False,'not-run',0,None],
                'incomplete/incorrect completed tool receipt')
            self.equal(report['contract_git'],CONTRACT,'tool receipt frozen contract')
            expected_plan = tool_plan(); self.equal(report['outer_actor_plan'],expected_plan,'independent58 plan')
            self.equal([len(report['commands']),len(report['checks'])],[58,58],'full tool command/preservation inventory')
            self.equal(report['final_tools'],report['tools'],'tool receipt final artifact identity differs')
            self.equal(len(report['tools']),6,'complete saved Core/Python/Lake/Lean tool inventory')
            for observed,expected in zip(report['tools'][:3],self.actual_elfs.values()):
                self.equal(dict(path=observed['path'],bytes=observed['bytes'],blob=observed['blob'],identity=observed['identity'][:6]),
                    expected,'saved ordinary-tool Core ELF differs from actual build')
            self.equal(report['Core_correspondence']['review'],self.review,'tool receipt Core authority')
            self.equal(report['build_approval']['build'],self.authority,'tool receipt actual build authority')
            applies = 0
            for planned,row,check in zip(expected_plan,report['commands'],report['checks']):
                self.equal([row[k] for k in ('label','expected_exit','returncode','outcome','validated')],
                    [planned['label'],planned['expected_exit'],planned['expected_exit'],'completed',True],'tool actor completion/order')
                self.equal(check['label'],row['label'],'tool preservation association')
                channels = []
                for channel in ('stdout','stderr'):
                    info = row[channel]; path = Path(info['path'])
                    need(path.is_relative_to(self.tools_root),'tool stream outside selected original root')
                    raw,fact = self.transaction_read(self.tools_root,path.relative_to(self.tools_root).as_posix())
                    self.equal(fact,info,'complete saved tool stream/stat8'); channels.append(raw)
                stdout,stderr = channels
                need((not stderr and bool(stdout)) if row['returncode'] == 0 else (not stdout and bool(stderr)),'tool return channel')
                reply = self.rt.decode((stdout if row['returncode'] == 0 else stderr).decode())
                if row['returncode'] == 2: self.equal(reply['status'],'rejected','tool refusal envelope')
                if row['label'] in ('interpreted-apply','compiled-apply'):
                    applies += 1; key = row['label'].removesuffix('-apply')+'/main/source.vive'
                    self.equal({k:v for k,v in check['before'].items() if k != key},
                        {k:v for k,v in check['after'].items() if k != key},'actual edit changed sibling/provider')
                    for snapshot,raw in [(check['before'],self.before),(check['after'],self.after)]:
                        self.equal([snapshot[key]['bytes'],snapshot[key]['blob']],[len(raw),blob(raw)],'actual whole edit source bytes')
                    need(check['before'][key]['identity'][:2] != check['after'][key]['identity'][:2],'actual replace did not change inode')
                    self.equal(check['before'][key]['identity'][5:],check['after'][key]['identity'][5:],'actual edit mode/owner/link')
                    self.equal(reply['status'],'applied','actual publication result')
                else: self.equal(check['before'],check['after'],'nonpublication tool preservation')
            self.equal(applies,2,'both actual engine edits required')
            raw,fact = self.transaction_read(self.tools_root,'edited-runtime-handoff.json')
            self.equal(report['edited_runtime_handoff'],fact,'report-to-handoff exact association')
            self.equal([handoff[k] for k in ('schema','status','source_revision','contract_git','engine','runtime_executed','source_mode','provider_mode')],
                ['pattern-in-scope-edited-tool-handoff/1','verified-tools-runtime-not-run',producing,CONTRACT,'compiled',False,0o640,0o640],
                'actual compiled handoff contract')
            self.source_path = self.bind_pair('source',approval['source'],'work/compiled/main/source.vive',self.after)
            self.reader = self.bind_pair('provider',approval['provider'],'work/compiled/main/provider.vive',self.provider_raw)
            for key,path in [('source',self.source_path),('provider',self.reader)]: self.equal(handoff[key],self.pair[path][1],'handoff actual path/stat8/bytes')
            for key in ('source','provider'):
                relative='compiled/main/'+self.packet['workspace'][key]
                self.equal(handoff[key],report['checks'][-1]['after'][relative],'actual pair not associated with final transaction snapshot')
            self.equal([handoff['Source_blob'],handoff['provider_blob']],[blob(self.after),blob(self.provider_raw)],'top-level actual pair blobs')
            self.equal(handoff['behavior_literals'],self.packet['behavior_literals'],'handoff is not an oracle')
            self.equal(handoff['actual_tools'],report['final_tools'],'handoff tool custody')
            self.r.data['transaction_prerequisite'] = dict(approval_git=a.tool_approval_git,approval_blob=a.tool_approval_blob,
                approval_path=TOOL_APPROVAL,approval=approval,complete_tool_commands=58,actual_pair={str(p):f for p,(_,f) in self.pair.items()},
                limit='Root reviewed exact report/handoff plus bounded stream/plan/preservation checks; not a full independent CLI semantic auditor')
            self.pair_guard()

        def make_rows(self):
            rows = []; literals = self.packet['behavior_literals']
            self.equal([x['id'] for x in literals],['wrapper-edited-Ok9','wrapper-keep-Err0-over-cleanup9','wrapper-produced-Byte64-trap'],'frozen3 history order')
            for item,result in zip(literals,[['Ok',9],['Err',0],['Trap']]):
                self.equal([item['entry'],item['inputs']],['run',[0]],'one exact run input')
                native = item['after']['native']
                row = dict(id=item['id'],inputs=deepcopy(item['inputs']),provider_kind='reader',provider=deepcopy(item['provider']),
                    result=result,events=deepcopy(native['events']),custody={k:native[k] for k in
                    ('acquisitions','read_attempts','close_attempts','finalizations','live')},literal_reference=deepcopy(item['after']['reference']),
                    literal_native=deepcopy(native),literal_native_arguments=deepcopy(item['native_arguments']))
                self.equal(self.r.h['codec'].reference_literal(row,'result'),row['literal_reference'],'manual Reference codec consistency')
                self.equal(self.r.h['codec'].native_literal(row,'result'),row['literal_native'],'manual full physical codec consistency')
                self.equal(self.r.h['codec'].native_arguments(row),row['literal_native_arguments'],'manual argument codec consistency'); rows.append(row)
            self.rows = rows

        def make_plan(self):
            r = self.r; self.plan = []
            def add(label,kind,argv,timeout=180,binary=None,native=False):
                self.plan.append(dict(label=label,kind=kind,argv=list(map(str,argv)),timeout=timeout,
                    binary=str(binary) if binary else None,native=native))
            def check(label,path): add(label,'Core-check',[ROOT/'core/.lake/build/bin/vive','check',path])
            def snapshot(label,path): add(label,'snapshot',[ROOT/'core/.lake/build/bin/declarations','--snapshot',path])
            def source(label,action,entry=None,style=None,output=None):
                words = [r.tools['python'],'-B',ROOT/current.LEGACY,'--_source',action,self.source_path,self.reader,
                    r.out/'snapshots/edited-provider-snapshot.json','--expect-optimize','0','--mode-evidence',r.out/'python-modes'/(label+'.json')]
                for flag,value in [('--entry',entry),('--style',style),('--output',output)]:
                    if value is not None: words.extend([flag,value])
                add(label,'Source',words)
            check('edited-provider-check',self.reader); snapshot('edited-provider-snapshot',self.reader)
            source('edited-Source-check','check'); source('edited-full-API','api'); source('edited-selected-API','api',entry='run')
            for style in ('inline','shared'):
                label='edited-'+style; directory=r.out/label; core=directory/'client.vive'; binary=directory/'native-O2'
                source(label+'-emit','emit',entry='run',style=style,output=core)
                check(label+'-Core-check',core); snapshot(label+'-snapshot',core)
                for number,row in enumerate(self.rows,1):
                    prefix=label+'-Reference-'+str(number); root=directory/'Reference'/str(number)
                    check(prefix+'-reader-check',root/'reader.vive'); check(prefix+'-client-check',root/'client.vive')
                    add(prefix,'Reference',[r.tools['lake'],'env',r.tools['lean'],'--run',ROOT/'surface/tests/results/Reference.lean',
                        root/'client.vive','surface_export',','.join(map(str,row['inputs']))],300)
                export=[ROOT/'core/.lake/build/bin/nativeC','export',core,'surface_export','vive_r2_entry']
                for suffix,grant in [('missing',None),('Source',self.source_path),('importing',core)]:
                    add(label+'-denial-'+suffix,'grant-denial',export+([] if grant is None else ['--trust-foreign-module',grant]))
                add(label+'-export','C-export',export+['--trust-foreign-module',self.reader])
                add(label+'-O2-build','C-build',[r.tools['cc'],'-std=c11','-O2','-Werror=implicit-function-declaration',
                    '-Werror=incompatible-pointer-types','-DVIVE_OBSERVER_REPORT','-DVIVE_R2_INPUT_WORDS=1','-I',ROOT/'core/runtime',
                    directory/'generated.c',self.transport,self.observer,'-o',binary],300,binary)
                for number,row in enumerate(self.rows,1): add(label+'-O2-'+str(number),'native',[binary,*row['literal_native_arguments']],30,binary,True)
            check('edited-provider-final-check',self.reader); snapshot('edited-provider-final-snapshot',self.reader)
            self.equal([len(self.plan),len({x['label'] for x in self.plan})],[47,47],'strict finite actor plan')
            self.labels=[x['label'] for x in self.plan]; r.data['actor_plan']=deepcopy(self.plan)
            r.data['planned']=dict(target_actors=47,Source=5,Core_checks=16,snapshots=4,Reference=6,C_exports=2,grant_denials=6,native_builds=2,native=6,owned_ELFs=2)
            self.keep(r.out/'plan.json',json.dumps(dict(actors=self.plan,planned=r.data['planned']),indent=2)+'\n','pretarget-exact-edited-plan')

        def preflight(self):
            a=self.args; r=self.r; need(sys.flags.optimize == 0 and sys.platform.startswith('linux'),'normal Source/Linux physical gate required')
            for value in (a.source_revision,a.baseline_report_blob,a.audit_revision,a.audit_blob,a.tool_approval_git,a.tool_approval_blob): pin(value)
            need(a.baseline_root.resolve() == a.baseline_root and a.baseline_root.is_dir(),'canonical completed runtime evidence')
            r.bind(a.source_revision,PUBLIC); r.bind(PRODUCTS,PRODUCT_PATH)
            need(blob(self.baseline_read('$RUN_ROOT/report.json')) == a.baseline_report_blob,'external completed fbdfa report blob')
            raw=git('show',a.audit_revision+':'+products.AUDIT_PATH); need(blob(raw) == a.audit_blob,'external saved-auditor source')
            path=self.keep(r.out/'saved-auditor.py',raw.decode(),'Root-selected-independent-runtime-auditor')
            self.auditor=importlib.util.module_from_spec(importlib.util.spec_from_file_location('_edited_scope_auditor',path))
            need(self.auditor.__name__ not in sys.modules,'reused auditor'); sys.modules[self.auditor.__name__]=self.auditor
            exec(compile(raw,str(path),'exec',dont_inherit=True,optimize=0),self.auditor.__dict__); self.equal=self.auditor.same
            self.baseline,self.audit_result=self.full_baseline_audit(); self.compiler_review()
            self.equal(r.git('rev-parse',a.source_revision+':surface/compiler').strip(),COMPILER_TREE,'unknown compiler postimage')
            self.authority=self.rt.decode(self.frozen(products.APPROVAL,current.APPROVAL_PATH))['build']
            self.review=self.rt.decode(self.frozen(products.INTAKE,current.INTAKE_PATH))
            self.equal(self.authority,self.baseline.approved,'fixed build authority differs'); self.equal(self.review,self.baseline.review,'fixed intake differs')
            self.equal([a.lake,a.cc,r.tools['python']],[self.authority['command'][0],products.CC_TOOL,products.PYTHON_TOOL.replace('$VIVE_ROOT',str(ROOT))],'actual selected tools')
            self.actual_elfs={}
            for name,expected in zip(('vive','declarations','nativeC'),self.authority['tool_artifacts']):
                path=ROOT/'core/.lake/build/bin'/name; self.equal(r.h['focus'].elf(path),expected,'actual Core ELF differs')
                self.actual_elfs[path]=expected; r.identities[path]=old.identity(path)
            r.data['core_tools_built_from']=products.BUILD; r.data['Core_source_correspondence']=self.review
            self.keep(r.out/'actual-build.json',self.baseline_read('$RUN_ROOT/actual-build.json').decode(),'fixed-approved-actual-build')
            for line in r.git('ls-tree','-r',a.source_revision,'--','core/runtime').splitlines():
                _,path=line.split('\t'); r.bind(a.source_revision,path)
            self.packet=self.rt.decode(self.frozen(CONTRACT,HERE+'normal-tools/cases.json'))
            self.before=self.frozen(CONTRACT,HERE+'normal-tools/before.vive').encode()
            self.after=self.frozen(CONTRACT,HERE+'normal-tools/after.vive').encode()
            self.provider_raw=self.frozen(CONTRACT,HERE+'normal-tools/provider.vive').encode()
            self.equal(blob(self.provider_raw),'aa3cdb92e5f1d93ce57dcd991b9fdff7f07fb614','frozen no-import Reader source')
            self.admit_tools(); self.make_rows()
            for relative in (old.ADIR+'adapters.py',old.OLD+'reference.py'):
                self.keep(r.out/'adapter-tree'/relative,self.frozen(old.ADAPTER,relative),'qualified-raw-leaf-helper')
            self.adapter=old.checked_loaded(r.out/'adapter-tree'/old.ADIR/'adapters.py','_edited_scope_raw_leaf')
            need(Path(self.adapter._legacy.__file__).resolve() == r.out/'adapter-tree'/old.OLD/'reference.py','wrong adapter legacy origin')
            self.observer=r.out/'observer-tree'/old.ADIR/'observer.c'
            for relative in (old.ADIR+'observer.c',old.OLD+'observer.c'):
                self.keep(r.out/'observer-tree'/relative,self.frozen(old.ADAPTER,relative),'qualified-physical-FILE-observer')
            self.transport=self.keep(r.out/'transport/result.c',self.frozen(old.TRANSPORT,old.SCOPES+'transport/result.c'),'typed-Result2-transport')
            self.providers={'reader':dict(root=self.reader,closure=[(self.reader,self.provider_raw.decode())],
                interface=deepcopy(self.baseline.providers['reader']['interface']),snapshot=r.out/'snapshots/edited-provider-snapshot.json')}
            self.make_plan(); r.data.update(status='running',runtime_prerequisites=dict(producer=products.BASELINE,
                report_blob=a.baseline_report_blob,audit_git=a.audit_revision,audit_blob=a.audit_blob,complete_saved_audit=self.audit_result),
                selected_tool_aliases={str(p):str(v) for p,v in self.tool_aliases.items()}); r.save()

        def run(self,label,argv,*,binary=None,native=False,timeout=180):
            index=len(self.r.data['commands']); need(index < len(self.plan),'unregistered edited actor')
            expected=self.plan[index]
            self.equal({k:expected[k] for k in ('label','argv','timeout','binary','native')},
                dict(label=label,argv=list(map(str,argv)),timeout=timeout,binary=str(binary) if binary else None,native=native),'exact registered edited actor')
            self.pair_guard(); done=old.Replay.run(self,label,argv,binary=binary,native=native,timeout=timeout); self.pair_guard(); return done

        def source(self,action,source,profile,label,**options):
            need(source == self.source_path and profile == 'reader','emit/check must use actual edited Source')
            done=old.Replay.source(self,action,source,profile,label,**options); self.markers.append(label); return done

        def snapshot(self,path,label,closure):
            value=old.Replay.snapshot(self,path,label,closure)
            if path == self.reader: self.equal(value['interface'],self.providers['reader']['interface'],'fresh full Reader interface')
            return value

        def source_map(self,core):
            value=self.rt.decode(core.with_suffix('.map.json').read_text())
            self.equal(set(value),{'mappings'},'complete source-map envelope')
            source_lines=self.after.decode().splitlines(); core_lines=core.read_text().splitlines(); seen=set()
            need(type(value['mappings']) is list and value['mappings'],'missing full actual source map')
            for row in value['mappings']:
                need({'core_line','line','column'} <= set(row) <= {'core_line','line','column','source'},'source-map fields')
                need(all(type(row[k]) is int for k in ('core_line','line','column')) and
                     1 <= row['core_line'] <= len(core_lines) and 1 <= row['line'] <= len(source_lines) and
                     1 <= row['column'] <= len(source_lines[row['line']-1])+1 and row['core_line'] not in seen,'source-map bounds/uniqueness')
                if 'source' in row: self.equal(row['source'],self.source_path.name,'map must name actual edited source')
                seen.add(row['core_line'])

        def exercise(self):
            r=self.r; provider=self.providers['reader']
            self.check(self.reader,'edited-provider-check'); self.snapshot(self.reader,'edited-provider-snapshot',provider['closure']); self.valid()
            for action,label,entry,literal in [('check','edited-Source-check',None,{**self.packet['flow']['check_literal'],'ownership_validated':True,'experimental_word_outcomes':False}),
                ('api','edited-full-API',None,self.packet['api']['full']),('api','edited-selected-API','run',self.packet['api']['selected_run'])]:
                value=self.rt.decode(self.success(self.source(action,self.source_path,'reader',label,entry=entry)))
                self.equal(value,literal,'whole frozen Source/API literal'); self.valid()
            for style in ('inline','shared'):
                label='edited-'+style; directory=r.out/label; directory.mkdir(); core=directory/'client.vive'
                value=self.rt.decode(self.success(self.source('emit',self.source_path,'reader',label+'-emit',entry='run',style=style,output=core)))
                self.equal(value,dict(status='emitted',core_admission='not-run',experimental_word_outcomes=False),'actual emission envelope'); self.valid()
                r.retain(core,role='fresh-actual-edited-Core'); r.retain(core.with_suffix('.map.json'),role='complete-actual-edited-source-map')
                self.source_map(core)
                self.check(core,label+'-Core-check'); snap=self.snapshot(core,label+'-snapshot',[(core,core.read_text()),*provider['closure']])
                self.validate_product(snap,'reader',1,style); self.valid()
                unit=dict(id=label,style=style,entry='run',source=str(self.source_path),core=str(core),rows=deepcopy(self.rows)); r.data['units'].append(unit)
                for number,row in enumerate(self.rows,1):
                    old.Replay.reference(self,unit,row,number,core,provider,directory)
                    self.equal(r.data['observations'][-1]['actual'],[row['literal_reference']],'complete manual after Reference; zero/trap/Fault distinction')
                export=[ROOT/'core/.lake/build/bin/nativeC','export',core,'surface_export','vive_r2_entry']
                for suffix,grant in [('missing',None),('Source',self.source_path),('importing',core)]:
                    done=self.run(label+'-denial-'+suffix,export+([] if grant is None else ['--trust-foreign-module',grant]))
                    need(done.returncode == 1 and not done.stdout and b'requires host trust' in done.stderr,'exact declaring grant refusal'); self.valid()
                generated=self.success(self.run(label+'-export',export+['--trust-foreign-module',self.reader]))
                r.h['codec'].check_c_abi(generated,1); self.valid(); cfile=self.keep(directory/'generated.c',generated,'actual-typed-Result2-C')
                binary=directory/'native-O2'; argv=[r.tools['cc'],'-std=c11','-O2','-Werror=implicit-function-declaration',
                    '-Werror=incompatible-pointer-types','-DVIVE_OBSERVER_REPORT','-DVIVE_R2_INPUT_WORDS=1','-I',ROOT/'core/runtime',
                    cfile,self.transport,self.observer,'-o',binary]
                self.equal(self.success(self.run(label+'-O2-build',argv,binary=binary,timeout=300)),'','native build stdout'); self.valid()
                elf=r.h['focus'].elf(binary); unit['native_ELF']=elf; self.native_outputs.append(elf); r.save()
                for number,row in enumerate(self.rows,1):
                    value=self.rt.decode(self.success(self.run(label+'-O2-'+str(number),[binary,*row['literal_native_arguments']],binary=binary,native=True,timeout=30)))
                    self.equal(value,row['literal_native'],'complete manual native REPORT/physical/events/custody/sentinels')
                    r.h['codec'].check_native(value,row,'result'); r.data['observations'].append(dict(backend='native',unit=label,mode='O2',history=row['id'],actual=value)); self.valid()
                self.equal(r.h['focus'].elf(binary),elf,'owned ELF bytes changed'); r.retire(binary,self.stage)

        def finish(self):
            r=self.r; self.check(self.reader,'edited-provider-final-check'); self.snapshot(self.reader,'edited-provider-final-snapshot',self.providers['reader']['closure']); self.valid()
            self.equal([len(r.data['commands']),len(self.validated),len(self.markers),len(r.data['units']),len(r.owned),len(r.retired)],
                [47,47,5,2,2,2],'complete edited actor/mode/unit/retirement inventory')
            self.equal([sum(x['backend'] == name for x in r.data['observations']) for name in ('Reference','native')],[6,6],'three after histories per style')
            need(all(x['validated'] is True for x in r.data['commands']),'unvalidated edited actor')
            _,final=self.full_baseline_audit(); self.equal(final,self.audit_result,'completed2612 evidence changed')
            self.pair_guard()
            for path,expected in self.actual_elfs.items(): self.equal(r.h['focus'].elf(path),expected,'final actual Core tool differs')
            for path,expected in self.transaction_inputs.items(): self.equal(self.read_actual(path)[1],expected,'completed tool prerequisite changed')
            r.guard('final'); r.data.update(status='completed-edited-targets-pending-final-cleanup',counts_executed=True,completed_actors=47,validated_actors=47,
                actual_Core_ELFs=list(self.actual_elfs.values()),actual_transaction_pair={str(p):fact for p,(_,fact) in self.pair.items()},normal_Source_markers=self.markers); r.save()

    return Edited


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('source-revision','baseline-report-blob','audit-revision','audit-blob','tool-approval-git','tool-approval-blob','lake'): parser.add_argument('--'+name,required=True)
    for name in ('baseline-root','artifacts'): parser.add_argument('--'+name,type=Path,required=True)
    parser.add_argument('--baseline-origin-root',type=Path,default=ROOT); parser.add_argument('--cc',default='/usr/sbin/clang'); a=parser.parse_args()
    need(sys.flags.optimize == 0 and Path(__file__).resolve() == ROOT/PUBLIC,'promote/freeze and invoke normal Source gate without -O')
    for name in ('source_revision','baseline_report_blob','audit_revision','audit_blob','tool_approval_git','tool_approval_blob'): pin(getattr(a,name))
    for name in ('baseline_root','artifacts','baseline_origin_root'): setattr(a,name,getattr(a,name).absolute())
    need(a.baseline_root.resolve() == a.baseline_root and a.baseline_root.is_dir() and
         a.artifacts.resolve() == a.artifacts and not os.path.lexists(a.artifacts) and
         not a.artifacts.is_relative_to(a.baseline_root) and not a.baseline_root.is_relative_to(a.artifacts),'fresh output must not alter the selected runtime corpus')
    approval_raw=git('show',a.tool_approval_git+':'+TOOL_APPROVAL)
    need(blob(approval_raw) == a.tool_approval_blob,'external tool approval object required before output creation')
    approved_relative=json.loads(approval_raw)['tools_root']
    need(type(approved_relative) is str and PurePosixPath(approved_relative).parts[:2] == ('.local','object-model-research') and
         len(PurePosixPath(approved_relative).parts) == 3 and PurePosixPath(approved_relative).as_posix() == approved_relative and
         '..' not in PurePosixPath(approved_relative).parts,'actual original tool task path required before output creation')
    original_tools=ROOT/approved_relative
    need(original_tools.resolve() == original_tools and original_tools.is_dir() and
         not a.artifacts.is_relative_to(original_tools) and not original_tools.is_relative_to(a.artifacts),'fresh output must not alter the original tool transaction')
    a.compiler_review_git,a.compiler_review_blob=COMPILER_REVIEW,COMPILER_BLOB
    products=load(PRODUCT_PATH,PRODUCTS,'_edited_scope_authority_methods')
    current=load(products.REPLAY_PATH,products.BASELINE,'_edited_scope_recorder')
    old=load(current.LEGACY,current.HELPER_GIT,'_edited_scope_stable_methods')
    c=None; failure=None
    try:
        c=receiver_class(products,current,old)(a); c.preflight(); c.exercise(); c.finish()
    except BaseException as error:
        failure=error
        if c is not None: c.r.fail(error,c.stage)
    finally:
        if c is not None:
            r=c.r
            for binary in r.owned:
                if binary in r.retired: continue
                try: r.retire(binary,'outer-edited-cleanup')
                except BaseException as error: r.fail(error,'outer-edited-cleanup'); failure=failure or error
            r.data['remaining_outputs']=[r.norm(p) for p in r.owned if p.exists() or p.is_symlink()]
            if r.data['remaining_outputs'] or (failure is None and len(r.data['cleanup']) != 2):
                error=ValueError('edited owned outputs not completely retired'); r.fail(error,'outer-edited-cleanup'); failure=failure or error
            r.data['status']='failed-actual-edited-wrapper-runtime' if failure else 'passed-actual-edited-wrapper-runtime'; r.save()
    if failure is not None: raise failure
    print('passed-actual-edited-wrapper-runtime'); return 0


if __name__ == '__main__': raise SystemExit(main())
