#!/usr/bin/env python3
"""Fresh focused-edits Source/Core Reference/native replay with explicit limits."""
import argparse
from copy import deepcopy
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import re
import stat
import sys

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents
            if (p/'AGENTS.md').is_file() and (p/'surface/AGENTS.md').is_file())
HERE = 'surface/tests/context/focused-edits/'
PUBLIC = HERE+'runtime.py'
SOURCE = '6a7f3830568132c2a3f2b62048d32d1a43cfe4a6'
PLAN = '883c45a7edcd1c9130f96296528a78725d10c8a4'
CORE_PACKET = 'c3536d893cb593494159e5b76d5b5329f6f5a9f2'
BUILD = '63560fe1d9c00933ff1e4430c1f282fa4c1f58e6'
CORE_TREE = 'f25b8ddd32e7e835a79a28dd756f4694e100454e'
ADAPTER = '5d082c9142a4f1dfafbf8233c9741bfcb844e050'
TRANSPORT = 'd9cefe1b98b08d908433bfe20e99a087be62404a'
ADIR = 'surface/authoring/count-resource/'
OLD = 'surface/tests/resources/count-iteration/'
SCOPES = OLD+'scopes/'
LATCH = 'surface/tests/count-iteration/latch/runtime.py'
POSITIVE = ADIR+'runtime.py'
CODEC = SCOPES+'runtime_codecs.py'
PROCESS = 'surface/tests/cross_layer/processes.py'
PREREQUISITES = SCOPES+'runtime_prerequisites.py'
LIMITS = ('Six informed edited-program tasks, frozen19 histories before/after; two Source emitters and '
          'one handwritten Core treatment. No editor application/refusal-preservation, facts/context/basis, '
          'static-guarantee parity, Rust/backend work, native theorem or cost/whole-agent claim. '
          'Scripted Reference is not physical FILE identity. Ordinary Source compiled queries still '
          'perform locked Lake dependency refreshes; outer actors do not count all nested processes.')


def require(value, message):
    if not value: raise ValueError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False)


def same(actual, expected, message):
    require(canonical(actual) == canonical(expected), message)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def load(path, name):
    require(path.resolve() == path and not path.is_symlink() and name not in sys.modules, 'unsafe/reused helper')
    module = importlib.util.module_from_spec(importlib.util.spec_from_file_location(name, path))
    sys.modules[name] = module
    # Direct source compilation for this helper; transitive imports remain a
    # separately named trusted ordinary-tool boundary, not captured provenance.
    exec(compile(path.read_bytes(), str(path), 'exec', dont_inherit=True, optimize=sys.flags.optimize), module.__dict__)
    return module


def line_edits(lines, edits):
    result = list(lines)
    for edit in edits:
        number = edit['line']-1
        require(type(edit['line']) is int and 0 <= number < len(result) and result[number] == edit['old'], 'wrong numbered Source edit anchor')
        require('\n' not in edit['new'] and '\r' not in edit['new'], 'edit changed Source line count')
        result[number] = edit['new']
    require(len(result) == 53, 'not Source53')
    return result


def literal_rows(packet, originals, codec):
    old = {row['id']: row for row in originals['cases']}
    rows = []
    for case in packet['cases']:
        for history in case['histories']:
            pointers = [history[k] for k in ('before_reuse', 'after_reuse') if k in history]
            require(not pointers or len(set(pointers)) == 1, 'reuse pointers disagree on stimulus')
            seed = old[pointers[0]] if pointers else history
            inputs = deepcopy(seed['inputs'])
            require(len(inputs) == 1 and all(type(n) is int and 0 <= n < 2**64 for n in inputs), 'not one word input')
            defaults = originals['controls'] if pointers else packet['controls_default']
            controls = {**deepcopy(defaults), **deepcopy(seed.get('control_changes', {}))}
            for edition in ('before', 'after'):
                if edition+'_reuse' in history:
                    reused = old[history[edition+'_reuse']]
                    events = deepcopy(reused['events'])
                    acquired = int(events[0] == 'open:ok')
                    # Frozen M01--M04 common observer contract, not a client run.
                    counts = [acquired, sum(e.startswith('read:') for e in events),
                              sum(e.startswith('close:') for e in events)]
                    answer = dict(result=deepcopy(reused['result']), events=events,
                                  custody=[*counts, counts[2], 0])
                else:
                    answer = deepcopy(history.get(edition, history.get('both')))
                    require(type(answer) is dict, 'missing frozen edition answer')
                codec.result_literal(answer['result'])
                events, custody = answer['events'], answer['custody']
                require(type(custody) is list and len(custody) == 5 and all(type(n) is int for n in custody), 'bad literal custody tuple')
                require(events and all(type(e) is str and e.partition(':')[0] in ('open','read','close') for e in events), 'unknown event prefix')
                acquired = int(events[0] == 'open:ok'); reads = sum(e.startswith('read:') for e in events); closes = sum(e.startswith('close:') for e in events)
                same(custody, [acquired, reads, closes, closes, 0], 'literal events/custody disagree')
                require(sum(e.startswith('open:') for e in events) == 1 and closes == acquired, 'literal lifecycle disagrees')
                rows.append(dict(id=history['id'], case=case['id'], edition=edition, inputs=inputs,
                    provider=deepcopy(controls), provider_kind='reader', events=events, result=answer['result'],
                    custody=dict(zip(('acquisitions','read_attempts','close_attempts','finalizations','live'),custody)),
                    classification=history['classification']))
    require(len(rows) == 38 and len({(r['id'],r['edition']) for r in rows}) == 38, 'not19 paired histories')
    return rows


def elf(path):
    info = path.lstat()
    require(path.resolve() == path and stat.S_ISREG(info.st_mode) and os.access(path, os.X_OK), 'unsafe Core ELF')
    identity = [info.st_dev,info.st_ino,info.st_size,info.st_mtime_ns,info.st_ctime_ns,info.st_mode]
    hashed = hashlib.sha1(b'blob '+str(info.st_size).encode()+b'\0')
    with path.open('rb') as stream:
        require(stream.read(4) == b'\x7fELF', 'not Core ELF'); stream.seek(0)
        for chunk in iter(lambda:stream.read(1024*1024),b''): hashed.update(chunk)
    after = path.lstat()
    same([after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns,after.st_ctime_ns,after.st_mode],identity,'ELF changed while hashing')
    return dict(path=str(path),bytes=info.st_size,blob=hashed.hexdigest(),identity=identity)


class Streams:
    """Keep complete actor streams, including failures, beside compact receipts."""
    def __init__(self, process): self.process, self.receiver = process, None
    def run_process(self, argv, **kwargs):
        capture = len(argv) > 2 and str(argv[1]) == str(ROOT/POSITIVE) and argv[2] == '--_exec'
        r = self.receiver
        if capture:
            require(r is not None, 'unbound actor stream recorder')
            kwargs['env'] = r.actor_env
            r.data['commands'][-1]['environment'] = dict(r.actor_env); r.save()
        try: result = self.process.run_process(argv, **kwargs)
        except BaseException as error:
            if capture: self.keep(r, getattr(error,'stdout','') or '', getattr(error,'stderr','') or '')
            raise
        if capture: self.keep(r, result.stdout, result.stderr)
        return result
    def keep(self, r, stdout, stderr):
        row = r.data['commands'][-1]; directory = r.out/'streams'/row['label']; directory.mkdir(parents=True)
        records = {}
        for name,value in [('stdout',stdout),('stderr',stderr)]:
            raw = value.encode('utf-8') if type(value) is str else value
            path = directory/(name+'.bin'); path.write_bytes(raw)
            records[name] = dict(path=r.norm(path),bytes=len(raw),blob=blob(raw))
            r.raw_files[path] = records[name]
        row['raw_streams'] = records; r.save()


def receiver_class(latch, positive, codec, abi, prerequisites, transport, core_contract):
    rt = positive.rt; Base = latch.receiver_class(positive)
    class Receiver(Base):
        def __init__(self,args,tools,processes):
            args.phase='focused-edited-runtime';args.fixture_revision=SOURCE
            super().__init__(args,tools,processes,abi)
            self.declared=[];self.raw_files={};self.elfs={};self.current_stage='setup'
            self.interfaces={};self.scripts={};self.sources=[];self.units=[]
            self.actor_env = {k:os.environ[k] for k in ('PATH','HOME','LANG','LD_LIBRARY_PATH','TMPDIR','VIVE_LOOP_PROFILE') if k in os.environ}
            self.actor_env.update(LC_ALL='C.UTF-8',TZ='UTC',**latch.ENV)
            self.data.update(format='focused-edited-runtime/1',status='running',limits=LIMITS,
                actual_core_tools_built_from=BUILD,core_tree=CORE_TREE,python_optimize=sys.flags.optimize,
                external_receipts=[],projections=[],raw_leaf_projections=[],grant_refusals=[],environment=self.actor_env)
            self.save()

        def guard(self,phase):
            super().guard(phase)
            same(self.git('status','--porcelain','--untracked-files=normal'),'','dirty producing checkout')
            for path,expected in self.elfs.items():
                info=path.lstat()
                require(path.resolve()==path and stat.S_ISREG(info.st_mode),'redirected Core tool')
                same([info.st_dev,info.st_ino,info.st_size,info.st_mtime_ns,info.st_ctime_ns,info.st_mode],expected['identity'],'Core ELF identity changed')

        def receipt(self,path,name):
            path=path.absolute();info=path.lstat()
            require(path.resolve()==path and stat.S_ISREG(info.st_mode) and info.st_uid==os.getuid(),'unsafe prerequisite report')
            text=path.read_text();self.receipts[path]=(text,[info.st_dev,info.st_ino,info.st_size,info.st_mtime_ns,stat.S_IMODE(info.st_mode)])
            target=self.out/'prerequisites'/name;target.parent.mkdir(parents=True,exist_ok=True)
            with target.open('x') as stream:stream.write(text)
            target.chmod(0o644);self.protected[target]=text
            self.data['external_receipts'].append(dict(path=self.norm(target),source=self.norm(path),bytes=len(text.encode()),blob=blob(text.encode())))
            def pairs(items):
                value={}
                for key,item in items:
                    require(key not in value,'duplicate prerequisite JSON key');value[key]=item
                return value
            def floating(value):
                number=float(value);require(math.isfinite(number),'nonfinite prerequisite metadata');return number
            def refuse(value):raise ValueError('nonfinite prerequisite metadata: '+value)
            self.save();return json.loads(text,object_pairs_hook=pairs,parse_float=floating,parse_constant=refuse)

        def frozen(self,pin,path,identity=None):
            text=self.git('show',pin+':'+path)
            if identity is not None:same(blob(text.encode()),identity,'wrong frozen Git object')
            self.retain(self.out/'inputs'/pin/path,text,role='frozen-source-data',git=pin,original=path)
            return text

        def setup(self):
            same(self.args.core_tools_built_from,BUILD,'wrong fresh Core build')
            same(self.git('rev-parse',BUILD+':core').strip(),CORE_TREE,'wrong build Core tree')
            same(self.git('rev-parse',self.args.source_revision+':core').strip(),CORE_TREE,'Core differs from fresh integrated build')
            helpers=[PUBLIC,LATCH,POSITIVE,latch.OLD,PROCESS,CODEC,OLD+'contract.py',latch.REFERENCE,
                     PREREQUISITES,SCOPES+'transport/check.py',HERE+'core-controls/check.py']
            for path in helpers:self.bind(self.args.source_revision,path)
            self.data['helper_inventory']=helpers
            for path in ('core','surface/compiler','surface/tools','surface/vive'):
                self.data['source_objects'][path]=self.git('rev-parse',self.args.source_revision+':'+path).strip()
            build=self.receipt(self.args.build_report,'fresh-Core-build.json')
            same([build[k] for k in ('status','revision','core_tree','exit_code','cwd','targets')],
                ['passed',BUILD,CORE_TREE,0,str(ROOT/'core'),['vive','declarations','nativeC']],'wrong fresh build receipt')
            same(build['command'],[self.tools['lake'],'build','vive','declarations','nativeC'],'wrong coherent build command')
            require(len(build['tool_artifacts'])==3,'missing actual post-build ELF identities')
            for name,expected in zip(('vive','declarations','nativeC'),build['tool_artifacts']):
                path=ROOT/'core/.lake/build/bin'/name;same(elf(path),expected,'current ELF differs from observed fresh build')
                self.elfs[path]=expected
            self.data['fresh_tool_artifacts']=list(self.elfs.values())
            self.data['build_correspondence']='Observed fresh build plus exact resulting ELF identities; not reproducible-build or executable/source proof.'
            packet_text=self.frozen(SOURCE,HERE+'cases.json','1fa1e9faa0b865c57f7440c22649c31ccf6c75df');self.packet=rt.decode(packet_text)
            p=self.packet['seed'];oracle=rt.decode(self.frozen(p['git'],p['path'],p['blob']))
            p=self.packet['original_histories'];originals=rt.decode(self.frozen(p['git'],p['path'],p['blob']))
            self.runtime_plan=rt.decode(self.frozen(PLAN,HERE+'runtime-plan.json','b71ccebf646f106a0620b2b718078277cf99dc12'))
            same([self.runtime_plan['Source_packet_revision'],self.runtime_plan['Core_packet_revision']],[SOURCE,CORE_PACKET],'wrong pre-target plan origins')
            self.rows=literal_rows(self.packet,originals,codec);self.data['literal_rows']=self.rows
            source_rows=[]
            for case in self.packet['cases']:
                before=line_edits(oracle['fixtures']['client.vive'],case['prepare'])
                after=line_edits(before,case['after'])
                for edition,lines in [('before',before),('after',after)]:
                    text='\n'.join(lines)+'\n';relative='Source/'+case['id']+'/'+edition+'.vive'
                    source_rows.append(dict(case=case['id'],edition=edition,lines=53,bytes=len(text.encode()),blob=blob(text.encode()),path=relative))
                    path=self.out/relative;self.retain(path,text,role='frozen-numbered-edited-Source')
                    self.sources.append(dict(case=case['id'],edition=edition,path=path,text=text))
            same(source_rows,self.runtime_plan['Source_units'],'Source materialization differs from pre-target blobs')
            provider=self.packet['provider'];provider_text=self.frozen(provider['git'],provider['path'],provider['blob'])
            self.provider=self.out/'provider.vive';self.retain(self.provider,provider_text,role='actual-declaring-Reader')
            for path in (ADIR+'adapters.py',OLD+'reference.py'):
                self.retain(self.out/'adapter-tree'/path,self.bind(ADAPTER,path),role='fresh-owned-raw-helper-source')
            self.adapter=load(self.out/'adapter-tree'/ADIR/'adapters.py','_focused_runtime_adapter')
            require(Path(self.adapter._legacy.__file__).resolve()==self.out/'adapter-tree'/OLD/'reference.py','wrong raw legacy helper')
            for name in ('check.py','driver.c','result.c'):self.bind(TRANSPORT,SCOPES+'transport/'+name)
            prerequisites.reader(self.receipt(self.args.reader_adapter_report,'Reader-qualified.json'),positive,self.adapter,ROOT)
            prerequisites.transport(self.receipt(self.args.transport_report,'Result2-qualified.json'),transport,ROOT)
            self.transport=self.out/'transport/result.c'
            self.retain(self.transport,self.frozen(TRANSPORT,SCOPES+'transport/result.c','94a05e098292bfd908679dcb59350cf491fa7280'),role='qualified-direct-Result2-transport')
            self.observer=self.out/'observer-tree'/ADIR/'observer.c'
            for path in (ADIR+'observer.c',OLD+'observer.c'):
                self.retain(self.out/'observer-tree'/path,self.frozen(ADAPTER,path),role='qualified-physical-observer')
            controls=[]
            for row in self.rows:
                self.adapter._legacy.validate_script(row['provider']);key=canonical(row['provider'])
                if key not in self.scripts:
                    ident='C%02d'%(len(self.scripts)+1);text=self.adapter.transform_provider(provider_text,row['provider'])
                    changes=positive.raw_leaf_projection(provider_text,text,self.adapter._legacy)
                    path=self.out/'scripts'/ident/'provider.vive';self.retain(path,text,role='raw-leaf-only-script')
                    self.scripts[key]=dict(id=ident,path=path,controls=row['provider']);controls.append(dict(id=ident,value=row['provider']))
                    self.data['raw_leaf_projections'].append(self.normalize(dict(id=ident,changes=changes)))
            same(controls,self.runtime_plan['controls'],'changed exact13 controls/order')
            groups=[]
            for case in self.packet['cases']:
                selected=[r for r in self.rows if r['case']==case['id'] and r['edition']=='before']
                for key in dict.fromkeys(canonical(row['provider']) for row in selected):
                    script=self.scripts[key]
                    chosen=[r for r in selected if canonical(r['provider'])==key]
                    if chosen:groups.append(dict(case=case['id'],control=script['id'],histories=[dict(id=r['id'],inputs=r['inputs']) for r in chosen]))
            same(groups,self.runtime_plan['Reference_groups'],'changed literal17 groups')
            base=self.frozen(CORE_PACKET,HERE+'core-controls/baseline.vive','734fd5ec0083b2f939363657aef392b2f2fbf8d7')
            manifest=rt.decode(self.frozen(CORE_PACKET,HERE+'core-controls/manifest.json','f2e9423a6cdef091251176f9bc82795e10fda621'))
            inventory=rt.decode(self.frozen(CORE_PACKET,HERE+'core-controls/materialized.json','7865c8383e6ac7fed074c9a1e2c74034c03c054c'))
            same(self.frozen(CORE_PACKET,HERE+'core-controls/provider.vive'),provider_text,'Core/Source providers differ')
            authored={}
            for case in manifest['cases']:
                first=core_contract.replace(base.encode(),case['prepare']).decode()
                authored[(case['id'],'before')]=first;authored[(case['id'],'after')]=core_contract.replace(first.encode(),case['after']).decode()
                if 'bad_neighbor' in case:authored[(case['id'],'bad')]=core_contract.replace(first.encode(),case['bad_neighbor']['replace']).decode()
            seen=set()
            for row in inventory['units']:
                key=(row['case'],row['kind']);require(key in authored and key not in seen,'duplicate/missing Core unit');seen.add(key)
                text=authored[key];same([len(text.encode()),blob(text.encode())],[row['bytes'],row['blob']],'Core unit differs from corrected frozen blob')
                require(row['path']=='fixtures/'+row['case']+'/'+row['kind']+'.vive','unsafe Core inventory path')
                path=self.out/'Core'/row['case']/(row['kind']+'.vive');self.retain(path,text,role='corrected-handwritten-Core')
                provider=path.parent/'provider.vive'
                if provider not in self.protected:self.retain(provider,provider_text,role='actual-Core-declaring-Reader')
                if row['kind']!='bad':self.add_unit(row['case'],row['kind'],'Core',path,provider,None)
            require(seen==set(authored) and len(seen)==15,'incomplete corrected Core15 materialization')
            for source in self.sources:
                for style in ('inline','shared'):
                    path=self.out/'units'/source['case']/source['edition']/style/'generated.vive'
                    self.add_unit(source['case'],source['edition'],style,path,self.provider,source)
            counts=dict(Source_versions=len(self.sources),Source_emission_styles=2,handwritten_Core_versions=12,exports=len(self.units),
                Reference_observations=sum(len(u['rows']) for u in self.units),Reference_batches=sum(len(u['groups']) for u in self.units),
                native_observations=3*sum(len(u['rows']) for u in self.units),C_builds_and_retirements=3*len(self.units),foreign_grant_denials=3*len(self.units))
            same(counts,self.runtime_plan['counts_per_Python_mode'],'changed pre-target observation/build/grant plan')
            self.data['coverage']=counts;self.plan=plan(self,latch,codec);self.data['planned_actors']=self.normalize(self.plan)
            self.data['planned_actor_count']=len(self.plan);self.data['unimplemented']='Atomic editor/refusal/facts/context/cost/static-parity gates; retained bad Core materializations have no runtime meaning.'
            self.guard('all-materializations-controls-and-actors-fixed-before-targets');self.save()

        def add_unit(self,case,edition,style,path,provider,source):
            rows=[r for r in self.rows if r['case']==case and r['edition']==edition]
            ident=case+'-'+edition+'-'+style
            unit=dict(id=ident,case=case,edition=edition,style=style,core=path,provider=provider,
                      source=source,entry='run' if style=='Core' else 'surface_export',rows=rows,groups=[],directory=self.out/'native'/ident)
            for key in dict.fromkeys(canonical(row['provider']) for row in rows):
                script=self.scripts[key]
                selected=[row for row in rows if canonical(row['provider'])==key]
                if selected:unit['groups'].append(dict(script=script,rows=selected,path=self.out/'Reference'/unit['id']/script['id']/'client.vive'))
            self.units.append(unit)

        def run(self,spec):
            return positive.Qualifier.run(self,spec)
    return Receiver


def plan(r,latch,codec):
    specs=[];core=ROOT/'core/.lake/build/bin';surface=[r.tools['python'],*(['-O'] if sys.flags.optimize else []),ROOT/'surface/vive']
    def add(label,kind,argv,**fields):specs.append(dict(label=label,kind=kind,argv=list(map(str,argv)),**fields))
    def snapshot(label,path,subject,**fields):
        add(label+'-check','admit',[core/'vive','check',path],**fields)
        add(label+'-snapshot','snapshot',[core/'declarations','--snapshot',path],path=str(path),subject=subject,**fields)
    def options():return ['--core-library',r.provider,'--lake',r.tools['lake'],'--core-query','compiled']
    add('cc-version','version',[r.tools['cc'],'--version']);add('lean-version','version',[r.tools['lake'],'env',r.tools['lean'],'--version'],cwd=str(ROOT/'core'))
    snapshot('provider-before',r.provider,'provider')
    for script in r.scripts.values():snapshot('script-'+script['id'],script['path'],'provider')
    for source in r.sources:
        label=source['case']+'-'+source['edition'];common=[source['path'],*options()]
        add(label+'-Source-check','Source-check',[*surface,'check',*common])
        for selected in (False,True):add(label+'-api-'+str(selected),'api',[*surface,'api',*common,*(['--entry','run'] if selected else [])],selected=selected)
    for unit in r.units:
        ident=unit['id'];directory=unit['directory'];source=unit['source']
        if source:add(ident+'-emit','emit',[*surface,'emit-core-export',source['path'],'--entry','run','--calls',unit['style'],
            '--export-name','surface_export','--output',unit['core'],'--map',directory/'map.json',*options()],unit=ident)
        snapshot(ident,unit['core'],'client',unit=ident)
        for group in unit['groups']:
            label=ident+'-'+group['script']['id'];snapshot(label,group['path'],'projection',unit=ident,group=group['script']['id'],project=True)
            add(label+'-Reference','Reference',[r.tools['lake'],'env',r.tools['lean'],'--run',ROOT/latch.REFERENCE,group['path'],unit['entry'],
                *(','.join(map(str,row['inputs'])) for row in group['rows'])],cwd=str(ROOT/'core'),unit=ident,group=group['script']['id'])
        export=[core/'nativeC','export',unit['core'],unit['entry'],'vive_r2_entry']
        source_path=next(s['path'] for s in r.sources if s['case']==unit['case'] and s['edition']==unit['edition'])
        for category,path in [('missing',None),('Source-path',source_path),('client-path',unit['core'])]:
            add(ident+'-'+category+'-denied','grant-denial',[*export,*(['--trust-foreign-module',path] if path else [])],unit=ident,category=category)
        add(ident+'-export','export',[*export,'--trust-foreign-module',unit['provider']],unit=ident)
        for mode,flags in latch.MODES.items():
            binary=directory/(mode+'.bin')
            add(ident+'-'+mode+'-build','build',[r.tools['cc'],'-std=c11',*flags,'-Werror=implicit-function-declaration',
                '-Werror=incompatible-pointer-types','-DVIVE_OBSERVER_REPORT','-DVIVE_R2_INPUT_WORDS=1','-I',ROOT/'core/runtime',
                directory/'generated.c',r.transport,r.observer,'-o',binary],unit=ident,binary=str(binary))
            for i,row in enumerate(unit['rows']):add(ident+'-'+mode+'-'+row['id'],'native',[binary,*codec.native_arguments(row)],
                unit=ident,history=row['id'],binary=str(binary),mode=mode,retire=i==len(unit['rows'])-1)
    snapshot('provider-after',r.provider,'provider')
    require(len(specs)==1064 and len({s['label'] for s in specs})==1064,'changed complete1064 actor plan')
    return specs


def api_literal(packet,selected):
    fields=packet['api_literal'];domains=deepcopy(fields['full_domains'])
    if selected:domains={key:value for key,value in domains.items() if key in fields['selected_run_domain_keys']}
    value=dict(profile=fields['profile'],module=fields['module'],domains=domains,
               functions={key:deepcopy(item) for key,item in fields['functions'].items() if not selected or key=='run'})
    return dict(value,fingerprint=hashlib.sha256(canonical(value).encode()).hexdigest())


def interface_literal(core_contract,style):
    value=core_contract.expected_interface()
    if style=='Core':return value
    root=deepcopy(value['procedures'][0]);root['name']='surface_export'
    for formal,name in zip(root['formals'],('v2','v0','v1')):formal['name']=name
    if style=='shared':root['formals'][0].pop('valueInput')
    value['procedures']=[root,*value['procedures'][2:]]
    return value


def execute(r,latch,positive,codec,abi,core_contract):
    rt=positive.rt
    provider_interface=core_contract.expected_interface();provider_interface['procedures']=provider_interface['procedures'][2:]
    for spec in r.plan:
        r.current_stage=spec['label'];kind=spec['kind']
        unit=next((u for u in r.units if u['id']==spec.get('unit')),None)
        group=next((g for g in unit['groups'] if g['script']['id']==spec.get('group')),None) if unit else None
        if kind=='emit':
            unit['directory'].mkdir(parents=True,exist_ok=False)
            unit['core'].parent.mkdir(parents=True,exist_ok=True)
        if kind=='export' and not unit['directory'].exists():unit['directory'].mkdir(parents=True)
        if kind=='admit' and spec.get('project'):
            text,changes=rt.project_imports(r.regular(unit['core']),str(unit['core']),str(group['path']),str(unit['provider']),str(group['script']['path']))
            require(len(changes)==1,'projection touched an unexpected import')
            r.retain(group['path'],text,role='fresh-reversible-import-only-projection')
            r.data['projections'].append(r.normalize(dict(unit=unit['id'],control=group['script']['id'],changes=changes)))
        text=r.run(spec)
        if kind=='version':require(bool(text.strip()),'missing tool version')
        elif kind=='Source-check':
            value=rt.decode(text);same([value['status'],value['profile'],value['core_admission']],['checked','scalar-0','not-run'],'Source check failed/overclaimed')
        elif kind=='api':same(rt.decode(text),api_literal(r.packet,spec['selected']),'exact full/selected Source API changed')
        elif kind=='emit':
            same(text,'','emission wrote stdout');r.retain(unit['core'],role='fresh-Source-Core-product')
            mapping=unit['directory']/'map.json';r.retain(mapping,role='authored-Source-map');value=rt.decode(r.regular(mapping))
            require(value['source']==unit['source']['path'].name and value['mappings'],'missing/wrong authored map')
        elif kind=='admit':require(text.startswith('checked '),'missing actual Core admission')
        elif kind=='snapshot':
            value=r.normalize(rt.decode(text));path=r.norm(spec['path'])
            same(sorted(value),['entry','interface','sources','version'],'incomplete snapshot')
            same([value['version'],value['entry'],value['sources']],[1,path,rt.checked_sources(path,r.data['files'])],'ordered complete closure differs')
            expected=provider_interface if spec['subject']=='provider' else interface_literal(core_contract,unit['style'])
            same(value['interface'],expected,'complete public interface/val convention/private Reader boundary differs')
            if spec['subject']!='provider' and unit['style']!='Core':
                codec.check_core_abi(value['interface'],1);abi.check_abi(value['interface'],dict(style=unit['style'],rows=unit['rows'],outputs=2))
        elif kind=='Reference':
            actual=[rt.decode(line) for line in text.splitlines()]
            same(actual,[codec.reference_literal(row,'result') for row in group['rows']],'Reference ordinary result/trap/Fault differs')
            for row,value in zip(group['rows'],actual):r.data['observations'].append(dict(backend='Reference',unit=unit['id'],history=row['id'],actual=value))
        elif kind=='grant-denial':
            require('requires host trust for declaring module '+repr(r.norm(unit['provider'])) in r.data['commands'][-1]['stderr'],'wrong declaring-provider denial')
            r.data['grant_refusals'].append(dict(unit=unit['id'],category=spec['category']))
        elif kind=='export':
            codec.check_c_abi(text,1);r.retain(unit['directory']/'generated.c',text,role='fresh-exact-Result2-C-export')
        elif kind=='build':
            same(text,'','compiler wrote stdout');require(Path(spec['binary']) in r.binary_facts,'native output has no producing identity')
        elif kind=='native':
            row=next(row for row in unit['rows'] if row['id']==spec['history']);raw=rt.decode(text)
            result=codec.check_native(raw,row,'result')
            r.data['observations'].append(dict(backend='native',unit=unit['id'],history=row['id'],mode=spec['mode'],actual_raw=raw,actual_Result=result))
            if spec['retire']:r.retire(Path(spec['binary']),spec['label'])
        else:raise ValueError('unimplemented planned actor')
        r.validated.append(spec['label']);r.data['validated_stages'].append(spec['label']);r.save()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('source-revision','core-tools-built-from','lake','build-report','reader-adapter-report','transport-report','artifacts'):
        parser.add_argument('--'+name,required=True,type=Path if name.endswith('report') or name=='artifacts' else str)
    parser.add_argument('--cc',default='/usr/sbin/clang');args=parser.parse_args()
    require(Path(__file__).resolve()==ROOT/PUBLIC,'promote/review/commit producer before execution')
    require(sys.flags.optimize in (0,1),'normal/-O only')
    for pin in (args.source_revision,args.core_tools_built_from):require(re.fullmatch('[0-9a-f]{40}',pin) is not None,'full Git pins required')
    latch=load(ROOT/LATCH,'_focused_runtime_latch');positive=load(ROOT/POSITIVE,'_focused_runtime_recording')
    codec=load(ROOT/CODEC,'_focused_runtime_codec');abi=load(ROOT/OLD/'contract.py','_focused_runtime_abi')
    prereq=load(ROOT/PREREQUISITES,'_focused_runtime_prerequisites')
    transport=load(ROOT/SCOPES/'transport/check.py','_focused_runtime_transport')
    core_contract=load(ROOT/HERE/'core-controls/check.py','_focused_runtime_Core_contract')
    processes=load(ROOT/PROCESS,'_focused_runtime_processes');streams=Streams(processes);rt=positive.rt
    lake=rt.executable(args.lake)
    tools=dict(python=rt.executable(sys.executable),lake=lake,lean=rt.executable(str(Path(lake).parent/'lean')),cc=rt.executable(args.cc))
    r=receiver_class(latch,positive,codec,abi,prereq,transport,core_contract)(args,tools,streams);streams.receiver=r;error=None
    try:
        r.guard('initial');r.setup();execute(r,latch,positive,codec,abi,core_contract)
        same(r.validated,[s['label'] for s in r.plan],'missing/reordered validated actor')
        require(len(r.data['commands'])==len(r.declared)==1064 and len(r.data['projections'])==102 and
                len(r.data['grant_refusals'])==108 and len(r.data['cleanup'])==108,'incomplete actor/product/grant/retirement plan')
        same([sum(o['backend']==kind for o in r.data['observations']) for kind in ('Reference','native')],[114,342],'missing runtime observations')
        for command,intended in zip(r.data['commands'],r.declared):
            require(command['outcome']=='completed' and all(command[key]==value for key,value in intended.items()),'changed attempted actor identity')
        for path,expected in r.elfs.items():same(elf(path),expected,'Core ELF changed after campaign')
        r.data['final_ELF_objects_rechecked']=True
        for path,record in r.raw_files.items():
            raw=path.read_bytes();same([len(raw),blob(raw)],[record['bytes'],record['blob']],'raw streams changed')
        require(all(c['removed'] and c['absent'] and not c['consumers'] for c in r.data['cleanup']),'unsafe/incomplete output retirement')
        r.data['status']='validated-awaiting-final-guard';r.save()
    except BaseException as caught:
        error=caught;r.fail(caught,r.current_stage);r.data['status']='failed-focused-edited-runtime';r.save()
    finally:
        for binary in r.owned:
            if binary in r.retired:continue
            try:r.retire(binary,'failure-final')
            except BaseException as caught:
                if error is None:error=caught
                r.fail(caught,'output-retirement')
        r.data['remaining_outputs']=[r.norm(p) for p in r.owned if p.exists() or p.is_symlink()]
        r.data['recovered_bytes']=sum(c['bytes'] for c in r.data['cleanup'])
        r.data['recovered_allocated_bytes']=sum(c['allocated_bytes'] for c in r.data['cleanup'])
        try:r.guard('final')
        except BaseException as caught:
            if error is None:error=caught
            r.fail(caught,'final-guard')
        if error is not None:r.data['status']='failed-focused-edited-runtime'
        r.save()
    if error is not None:raise error
    r.data['status']='passed-focused-edited19-Source-Core-Reference-native';r.save()
    print(r.data['status'])


if __name__=='__main__':main()
