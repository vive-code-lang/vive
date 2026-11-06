#!/usr/bin/env python3
"""Read exact historical owner/count receipts without executing language targets.

Supports only the preserved be86 failed first prefix and554 completed replay.
Use --artifacts for the original retained tree and --origin-root for the ORIGINAL
canonical repository path used by its producer. Original path normalization is
not anonymization and does not rewrite files. Current Git lives at ROOT; archived
artifacts and original path basis remain separate. Installed old tool binaries
are not required: this is a historical reader, not a new tool-continuity audit.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import posixpath
import re
import stat
import subprocess

ROOT = Path(__file__).resolve().parents[3]
PROFILES = {
    'be86f130f562398debb36895e351da9b62553a36': dict(status='failed-informed-owner-count', commands=721, validated=720, native=466, builds=16, snapshots=77),
    '5547f9ec7bb32d73e44555c4425b119719c7271f': dict(status='passed-informed-owner-count-two-export-56', commands=763, validated=763, native=504, builds=18, snapshots=78),
}
CORE = 'a603557438004418a81ffba1eeaae8262180434d'
BASE = '7a9aa1b858579e54110695b1252e3bf868365551'
MANUAL = '0f01694437f9d7fc911b1e63668ede235fd0d37d'
BOUNDARY = '4ae304636052fab711414f4c5d3c43a6e1f46b68'
ADAPTER = '5d082c9142a4f1dfafbf8233c9741bfcb844e050'
OLD = 'surface/tests/resources/count-iteration/'
HERE = 'surface/authoring/count-resource/'
PROVIDER = OLD+'preserved/provider.vive'
INITIALIZERS = [p+'/__init__.py' for p in ('surface','surface/tests','surface/tests/cross_layer',
    'surface/tests/resources','surface/tests/resources/count-iteration')]
DEPS = ['core','surface/compiler','surface/tools','surface/vive',OLD.rstrip('/'),
    'surface/tests/results/Reference.lean','surface/tests/cross_layer/processes.py',*INITIALIZERS]
HELPERS = [HERE+'runtime.py',OLD+'runtime.py',OLD+'contract.py',OLD+'reference.py',
    'surface/tests/cross_layer/processes.py','surface/tests/results/Reference.lean',HERE+'adapters.py']
ADAPTER_INPUTS = [HERE+n for n in ('adapters.py','observer.c','adapter-probe.c','adapter-probe.vive.inc',
    'adapter-cases.json','adapter-fault-mapping.json','qualify_adapters.py')]+[OLD+n for n in
    ('reference.py','observer.c','preserved/provider.vive')]+['surface/tests/results/Reference.lean',
    'surface/tests/cross_layer/processes.py']
MODES = {'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined',
    '-fno-sanitize-recover=all','-fno-omit-frame-pointer']}
ENV = {'VIVE_LOOP_PROFILE':None,'ASAN_OPTIONS':'detect_leaks=1:halt_on_error=1:abort_on_error=1',
    'UBSAN_OPTIONS':'halt_on_error=1:print_stacktrace=1'}
SIGNATURES = {'raw_open':'in handle?:word data?:word ok handle data err data',
    'raw_read':'in handle:word data?:word ok handle data err handle data',
    'raw_close':'in handle:word data?:word ok data err data'}


def require(value, message):
    if not value: raise ValueError(message)


def canonical(value):
    return json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False)


def same(a,b,message):
    require(canonical(a)==canonical(b),message)


def decode(text):
    def pairs(rows):
        d={}
        for k,v in rows:
            require(k not in d,'duplicate JSON key '+k);d[k]=v
        return d
    def bad(value): raise ValueError('unexpected JSON number '+value)
    return json.loads(text,object_pairs_hook=pairs,parse_float=bad,parse_constant=bad)


_CACHE={}
def git(*args):
    require(args[0] in ('show','rev-parse','diff','check-ignore','ls-tree'),'non-read-only Git request')
    if args not in _CACHE:
        p=subprocess.run(['git',*args],cwd=ROOT,capture_output=True,timeout=30)
        require(p.returncode==0 and not p.stderr,'Git source read failed: '+repr(args))
        _CACHE[args]=p.stdout.decode('utf-8')
    return _CACHE[args]


def blob(revision,path):return git('rev-parse',revision+':'+path).strip()
def frozen(revision,path):return git('show',revision+':'+path)
def norm(text,origin_root,artifacts_relative):
    original_out=origin_root/artifacts_relative
    return str(text).replace(str(original_out),'$RUN_ROOT').replace(str(origin_root),'$VIVE_ROOT')


def physical(label,out):
    require(label=='$RUN_ROOT' or label.startswith('$RUN_ROOT/'),'artifact path not rooted in retained tree')
    suffix=label.removeprefix('$RUN_ROOT').lstrip('/')
    require(not suffix or posixpath.normpath(suffix)==suffix and '..' not in Path(suffix).parts,'noncanonical retained path')
    return out/suffix


def canonical_directory(path,label):
    require(path.is_absolute() and str(path)==posixpath.normpath(str(path)) and '..' not in path.parts,
        'use a canonical absolute '+label)
    return path



def original_native(row):
    e=row['observer_extension'];s=e['public_output_sentinels']
    return dict(ok=row['expected_public']['ok'],words=row['expected_public']['words'],
        outputs_before=s['before'],outputs_after=s['after'],events=row['expected_native']['events'],
        physical={k:v for k,v in e['physical_liveness'].items() if k!='live_after_entry'},
        **{k:e[k] for k in ('acquisitions','read_attempts','close_attempts','finalizations','live')})


def native_argv(row):
    p=row['provider'];data=p['bytes']+[0]*(3-len(p['bytes']))
    return [*row['inputs'],int(p['open_refused']),p['open_code'],p['read_error_at'],
        p['read_code'],int(p['close_refused']),p['close_code'],len(p['bytes']),*data]


def api(entry):
    domains=dict(Count=[0,3],Mode=[0,5],Byte=[0,63],Small=[0,3],Total=[0,255],Code=[0,63],Done=[0,0])
    if entry:domains={k:v for k,v in domains.items() if k not in ('Small','Done')}
    x=dict(profile='scalar-0',module='retained_reader_loops',domains=domains,
        functions={name:dict(parameters=[['limit','Count'],['mode','Mode'],['value','Byte']],result='Report')
            for name in ([entry] if entry else ['run','early'])},
        sums=dict(Report=[['Ok',['Total']],['Read',['Code']],['Cleanup',['Code']],
            ['Both',['Code','Code']],['Open',['Code']]]))
    return dict(x,fingerprint=hashlib.sha256(canonical(x).encode()).hexdigest())


def scripted_provider(source,p):
    """Reconstruct only the bounded input tape, never an expected client answer."""
    attempt=cursor=0;read=[];states=[0]
    if not p['open_refused']:
        for a in range(1,7):
            before=attempt*4+cursor
            if a==p['read_error_at']:ok,value=False,p['read_code']
            elif cursor==len(p['bytes']):ok,value=False,0
            else:ok,value=True,p['bytes'][cursor];cursor+=1
            attempt=a;after=attempt*4+cursor;states.append(after)
            read += [f'eq handle {before} else adapter_next_{a}',f'set handle {after}',f'set data {value}',
                'return '+('ok' if ok else 'err'),f'adapter_next_{a}:']
    read+=['fault']
    close=[]
    if p['open_refused']:close=['fault']
    else:
        for i,state in enumerate(states):close += [f'eq handle {state} -> adapter_close adapter_close_next_{i}',f'adapter_close_next_{i}:']
        close += ['fault','adapter_close:','drop handle',f"set data {p['close_code']}",'return '+('err' if p['close_refused'] else 'ok')]
    opened=[f"set data {p['open_code']}",'return err'] if p['open_refused'] else ['set handle 0','set data 0','return ok']
    bodies={'raw_open':opened,'raw_read':read,'raw_close':close};changes=[]
    for name,sig in SIGNATURES.items():
        before=f'private foreign trusted nounwind proc {name} c vloop_{name[4:]} {sig}\n'
        after=f'private proc {name} {sig}\n  '+ '\n  '.join(bodies[name])+'\nend\n'
        require(source.count(before)==1,'raw declaration not unique')
        source=source.replace(before,after);changes.append(dict(name=name,before=before,after=after))
    return source,changes


def contracts():
    old=decode(frozen(BASE,OLD+'legacy/observations.json'));add=decode(frozen(BOUNDARY,HERE+'boundaries/cases.json'))
    require(len(old['cases'])==20 and len(add['cases'])==36,'frozen row count changed')
    rows=[];scripts={}
    for cohort,items in [('original20',old['cases']),('informed36',add['cases'])]:
        for x in items:
            row=dict(x,cohort=cohort)
            row['reference_literal']=dict(inputs=x['inputs'],**x['expected_public'])
            row['native_literal']=original_native(x) if cohort=='original20' else x['expected_native']
            same(x.get('expected_reference',x.get('expected_Reference')),row['reference_literal'],'frozen reference codec mismatch')
            if cohort=='informed36':same(x['native_argv'],native_argv(x),'frozen native input mismatch')
            key=canonical(x['provider'])
            if key not in scripts:scripts[key]=dict(id=f'provider-{len(scripts):02}',controls=x['provider'])
            rows.append(row)
    require(len({x['id'] for x in rows})==56 and len(scripts)==14,'row/provider identity changed')
    units=[]
    for treatment in ('inline','shared','manual'):
        for entry in ('run','early'):
            label=treatment+'-'+entry;location='$RUN_ROOT/units/'+label
            selected=[x for x in rows if x['entry']==entry]
            groups=[dict(script=s,rows=[x for x in selected if canonical(x['provider'])==k],
                path='$RUN_ROOT/reference/'+label+'/'+s['id']+'/client.vive') for k,s in scripts.items()
                if any(canonical(x['provider'])==k for x in selected)]
            units.append(dict(id=label,treatment=treatment,entry=entry,location=location,
                core='$RUN_ROOT/tree/'+HERE+'control.vive' if treatment=='manual' else location+'/generated.vive',
                procedure=entry if treatment=='manual' else 'surface_export',rows=selected,groups=groups))
    return rows,scripts,units


def actors(tools,scripts,units):
    """Independently enumerate the public command program from frozen rows."""
    result=[];core='$VIVE_ROOT/core/.lake/build/bin/';provider='$RUN_ROOT/tree/'+PROVIDER
    source='$RUN_ROOT/source/source.vive';manual='$RUN_ROOT/tree/'+HERE+'control.vive'
    options=['--core-library',provider,'--core-query','compiled','--lake',tools['lake']]
    def add(label,kind,argv,**facts):result.append(dict(label=label,kind=kind,argv=argv,**facts))
    def snap(label,path,**facts):
        add(label+'-check','admit',[core+'vive','check',path],**facts)
        add(label+'-snapshot','snapshot',[core+'declarations','--snapshot',path],path=path,
            **{k:v for k,v in facts.items() if k!='project'})
    add('lean-version','lean-version',[tools['lake'],'env','lean','--version'],cwd='$VIVE_ROOT/core')
    add('cc-version','cc-version',[tools['cc'],'--version'])
    snap('provider-before',provider,subject='provider')
    add('Source-check','Source-check',[tools['python'],'$VIVE_ROOT/surface/vive','check',source,*options])
    for entry in (None,'run','early'):
        add('Source-api-'+(entry or 'full'),'api',[tools['python'],'$VIVE_ROOT/surface/vive','api',source,
            *(['--entry',entry] if entry else []),*options],entry=entry)
    snap('manual-graph',manual,subject='manual')
    for s in scripts.values():snap(s['id'],'$RUN_ROOT/scripted/'+s['id']+'/provider.vive',subject='script')
    for u in units:
        label=u['id'];location=u['location']
        if u['treatment']!='manual':
            add(label+'-emit','emit',[tools['python'],'$VIVE_ROOT/surface/vive','emit-core-export',source,
                '--entry',u['entry'],'--calls',u['treatment'],'--export-name','surface_export','--output',u['core'],
                '--map',location+'/source-map.json',*options],unit=label)
            snap(label,u['core'],subject='client',unit=label)
        for g in u['groups']:
            prefix=label+'-'+g['script']['id']
            snap(prefix+'-projection',g['path'],subject='projection',unit=label,group=g['script']['id'],project=True)
            add(prefix+'-Reference','Reference',[tools['lake'],'env','lean','--run',
                '$VIVE_ROOT/surface/tests/results/Reference.lean',g['path'],u['procedure'],
                *[','.join(map(str,r['inputs'])) for r in g['rows']]],cwd='$VIVE_ROOT/core',unit=label,group=g['script']['id'])
        export=[core+'nativeC','export',u['core'],u['procedure'],'vive_loop']
        add(label+'-missing-grant','grant-denial',export)
        add(label+'-wrong-grant','grant-denial',[*export,'--trust-foreign-module',source])
        add(label+'-export','export',[*export,'--trust-foreign-module',provider],unit=label)
        for mode,flags in MODES.items():
            binary=location+'/'+mode+'.bin'
            add(label+'-'+mode+'-build','build',[tools['cc'],'-std=c11',*flags,'-DVIVE_OBSERVER_REPORT',
                '-I','$VIVE_ROOT/core/runtime',location+'/generated.c','$RUN_ROOT/tree/'+HERE+'observer.c',
                '-o',binary],binary=binary)
            for i,row in enumerate(u['rows']):
                add(label+'-'+mode+'-'+row['id'],'native',[binary,*map(str,native_argv(row))],unit=label,
                    row=row['id'],binary=binary,retire=i==len(u['rows'])-1)
    snap('provider-after',provider,subject='provider')
    require(len(result)==763 and len({s['label'] for s in result})==763,'independent actor count changed')
    return result


def imports(path,text):
    result=[]
    for line in text.splitlines():
        parts=line.split('#',1)[0].split()
        if parts and parts[0]=='import':
            require(len(parts)==2 and not parts[1].startswith('/'),'invalid concrete import')
            result.append(posixpath.normpath(posixpath.join(posixpath.dirname(path),parts[1])))
    return result


def closure(entry,files):
    found=[];seen=set()
    def visit(path):
        if path in seen:return
        seen.add(path);require(path in files,'unknown checked source '+path)
        found.append([path,files[path]])
        for child in imports(path,files[path]):visit(child)
    visit(entry);return found


def check_c(text):
    defs=re.findall(r'\bbool\s+vive_loop\s*\(([^()]*)\)\s*\{',text)
    require(len(defs)==1,'C wrapper not unique')
    params=defs[0].split(',');require(len(params)==6,'C ABI arity not six')
    for i,p in enumerate(params):
        p=re.sub(r'\b(?:restrict|__restrict|__restrict__)\b','',p).strip()
        rx=r'uint64_t\s+[A-Za-z_]\w*' if i<3 else r'uint64_t\s*\*\s*[A-Za-z_]\w*'
        require(re.fullmatch(rx,p) is not None,'C wrapper type/order differs')


def check_abi(interface,unit):
    selected='surface_export' if unit['treatment']!='manual' else unit['entry']
    names=[p['name'] for p in interface['procedures']]
    wanted=['run','early','open_reader','read_reader','close_reader'] if unit['treatment']=='manual' else ['surface_export','open_reader','read_reader','close_reader']
    same(sorted(names),sorted(wanted),'public/private procedure boundary changed')
    p=next(p for p in interface['procedures'] if p['name']==selected)
    same([p[k] for k in ('params','keyParams','orderParams')],[[],[],[]],'generic entry')
    same([{k:f[k] for k in ('ty','entry','ok','err')} for f in p['formals']],
        [dict(ty=dict(kind='word'),entry=True,ok=True,err=True)]*3+
        [dict(ty=dict(kind='word'),entry=False,ok=True,err=False)]*3,'Core ABI word masks changed')
    for i,f in enumerate(p['formals']):
        val=(i<3 and unit['treatment']!='shared')
        require(f.get('valueInput') is True if val else f.get('valueInput') is None or f.get('valueInput') is False,'Core val marker changed')
        require(all(f.get(k) is None for k in ('loanFrom','loanFromAny','pairedFrom')),'Core loan dependency changed')
    same(interface['nominals'],[dict(resource=True,params=[],name='Reader',hostOwned=False,fields=[],constructible=False,anchor=None)],'opaque Reader schema changed')


def audit(report, artifacts, origin_root, supplied=None):
    report=report.absolute();out=artifacts.absolute()
    canonical_directory(origin_root,'original repository basis')
    require(out.resolve()==out and out.is_dir() and not out.is_symlink(),'redirected retained tree')
    require(report.resolve()==report and report==out/'report.json' and not report.is_symlink(),'report must be the original retained tree report.json')
    data=decode(report.read_text()) if supplied is None else supplied
    SOURCE=data['source_revision'];require(SOURCE in PROFILES,'unsupported historical Source revision')
    profile=PROFILES[SOURCE];full=profile['commands']==763
    require(data['format']=='count-resource-cost-runtime-1' and data['status']==profile['status'],'unsupported status for exact historical Source profile')
    same(data['core_tools_built_from'],CORE,'actual Core tool pin changed')
    original_relative=data['artifacts_relative']
    require(type(original_relative) is str and original_relative.startswith('.local/') and
        posixpath.normpath(original_relative)==original_relative and '..' not in Path(original_relative).parts,
        'invalid original artifact path basis')
    require(original_relative=='.local/object-model-research/count-resource-cost-runtime-'+('02' if full else '01'),
        'unsupported original artifact identity')
    def normalize(value):return norm(value,origin_root,original_relative)
    same(data['environment'],ENV,'execution environment differs')
    same(data['tools'],dict(python='/usr/sbin/python3',lake='$VIVE_ROOT/.local/spec-tools/lean-4.19.0-linux/bin/lake',cc='/usr/sbin/clang'),'actual tool argv identities differ')
    expected_tools=[*data['tools'].values(),*['$VIVE_ROOT/core/.lake/build/bin/'+n for n in ('vive','declarations','nativeC')]]
    same(sorted(data['tool_files']),sorted(expected_tools),'missing or extra actual tool stat binding')
    same(data['coverage'],dict(original_histories=20,informed_boundaries=36,treatments=3,Source_checks=1,
        Source_APIs=3,Source_emissions=4,manual_graphs=1,manual_entries=2,scripted_providers=14,
        Reference_projections=57,Reference_batches=57,Reference=168,native=504,builds=18,retirements=18,commands=763),'claimed cohort coverage differs')
    require(data['remaining_outputs']==[],'remaining executable')
    rows,scripts,units=contracts();by_unit={x['id']:x for x in units};plan=actors(data['tools'],scripts,units)
    same(data['planned_actors'],plan,'predeclared actor program differs from independent enumeration')
    commands=data['commands'];require(len(commands)==profile['commands'],'wrong exact historical command count')
    same(data['validated_stages'],[x['label'] for x in plan[:profile['validated']]],'validated stage program differs')
    if full:
        same(data['first_failure'],None,'first failure cannot qualify')
        same(data['failures'],[],'failure cannot qualify')
        same(data['retirement_inspection_retries'],[],'actual second campaign unexpectedly claims inspection retries')
    else:
        same(data['first_failure'],dict(stage='manual-early-O0-CC-provider-early-close-err64',type='ValueError',
            message='cannot inspect same-UID process identity before output retirement: 1663581'),'original first failure changed')
        same(data['failures'],[data['first_failure']],'first failure omitted or extra failure')
        require('retirement_inspection_retries' not in data,'new producer metadata grafted onto original failed run')
    counts=Counter();interfaces={};by_command={}
    require(len({x['label'] for x in commands})==len(commands),'duplicate actual actor')
    files={x['path']:x['text'] for x in data['files']};require(len(files)==152==len(data['files']),'retained file inventory count')
    same(files['$RUN_ROOT/source/source.vive'],frozen(BASE,OLD+'legacy/candidate.vive'),'Source bytes changed')
    same(files['$RUN_ROOT/tree/'+PROVIDER],frozen(BASE,PROVIDER),'provider bytes changed')
    same(files['$RUN_ROOT/tree/'+HERE+'control.vive'],frozen(MANUAL,HERE+'control.vive'),'manual Core bytes changed')
    same(files['$RUN_ROOT/fixtures/original20.json'],frozen(BASE,OLD+'legacy/observations.json'),'original literals changed')
    same(files['$RUN_ROOT/fixtures/boundaries36.json'],frozen(BOUNDARY,HERE+'boundaries/cases.json'),'additive literals changed')
    for path in (HERE+'observer.c',OLD+'observer.c'):
        same(files['$RUN_ROOT/tree/'+path],frozen(SOURCE,path),'observer bytes changed')
    # All raw leaf transformations are reproduced separately from the producer.
    raw_changes=[]
    for s in scripts.values():
        text,changes=scripted_provider(frozen(BASE,PROVIDER),s['controls']);path='$RUN_ROOT/scripted/'+s['id']+'/provider.vive'
        same(files[path],text,'scripted provider tape/leaf bytes differ '+s['id'])
        raw_changes.append(dict(id=s['id'],path=path,original='$RUN_ROOT/tree/'+PROVIDER,controls=s['controls'],changes=changes))
    same(data['raw_leaf_projections'],raw_changes,'raw leaf reversal records changed')
    provider_interface=None
    for spec,cmd in zip(plan,commands):
        base=dict(label=spec['label'],kind=spec['kind'],argv=spec['argv'],cwd=spec.get('cwd','$VIVE_ROOT'),
            timeout=300 if spec['kind'] in ('build','Reference') else 180,
            launcher_argv=[data['tools']['python'],'$VIVE_ROOT/'+HERE+'runtime.py','--_exec',*spec['argv']])
        for k,v in base.items():same(cmd[k],v,'actual actor identity differs '+spec['label']+' '+k)
        require(cmd['outcome']=='completed' and type(cmd['returncode']) is int and type(cmd['stdout']) is str and type(cmd['stderr']) is str,'incomplete actor')
        denial=spec['kind']=='grant-denial'
        require(cmd['returncode']==(1 if denial else 0),'actual process failed '+spec['label'])
        require(not cmd['stdout'] and 'requires host trust' in cmd['stderr'] if denial else not cmd['stderr'],'unexpected actor stream '+spec['label'])
        by_command[cmd['label']]=cmd;counts[spec['kind']]+=1
        u=by_unit.get(spec.get('unit'));text=cmd['stdout']
        if spec['kind']=='Reference':
            g=next(g for g in u['groups'] if g['script']['id']==spec['group'])
            same([decode(line) for line in text.splitlines()],[r['reference_literal'] for r in g['rows']],'Reference literal/Fault mismatch '+spec['label'])
            counts['Reference_observations']+=len(g['rows'])
        elif spec['kind']=='native':
            r=next(r for r in u['rows'] if r['id']==spec['row'])
            same(decode(text),r['native_literal'],'physical native literal mismatch '+spec['label'])
        elif spec['kind']=='api':same(decode(text),api(spec['entry']),'full/selected Source API changed')
        elif spec['kind']=='Source-check':
            v=decode(text);same([v['status'],v['profile'],v['core_admission']],['checked','scalar-0','not-run'],'Source admission scope')
        elif spec['kind']=='snapshot':
            value=decode(text);same((value['version'],value['entry']),(1,spec['path']),'snapshot identity')
            same(value['sources'],closure(spec['path'],files),'complete checked snapshot closure differs')
            subject=spec['subject']
            if subject=='provider':
                provider_interface=value['interface'] if provider_interface is None else provider_interface
                same(value['interface'],provider_interface,'provider after changed')
            elif subject=='script':same(value['interface'],provider_interface,'raw leaf metadata differs')
            elif subject=='manual':
                for mu in units[-2:]:check_abi(value['interface'],mu);interfaces[mu['id']]=value['interface']
            else:
                check_abi(value['interface'],u)
                if subject=='client':interfaces[u['id']]=value['interface']
                else:same(value['interface'],interfaces[u['id']],'projection interface changed')
        elif spec['kind']=='export':
            check_c(text);same(files[u['location']+'/generated.c'],text,'native C export producer stream differs')
        elif spec['kind'] in ('emit','build'):same(text,'','nonempty file-producing stdout')
        elif spec['kind']=='admit':require(text.startswith('checked '),'Core graph admission missing')
        elif spec['kind']=='lean-version':require('version' in text and 'Lean' in text,'Lean identity absent')
        elif spec['kind']=='cc-version':require('clang' in text.lower() or 'gcc' in text.lower(),'C identity absent')
    # Reconstruct import-only projection, reverse every change and bind exact tapes.
    projections=[]
    for u in units:
        if u['treatment']!='manual':
            source=files[u['core']];m=decode(files[u['location']+'/source-map.json'])
            require(m['source']=='source.vive' and m['mappings'],'actual Source map missing')
            for mark in m['mappings']:
                require(all(type(mark.get(k)) is int and mark[k]>0 for k in ('core_line','line','column')),'invalid source map coordinate')
                require(mark['core_line']<=len(source.splitlines()) and mark['line']<=len(files['$RUN_ROOT/source/source.vive'].splitlines()),'Source map escapes actual products')
        source=files[u['core']]
        for g in u['groups']:
            changed=[];lines=source.splitlines(keepends=True)
            for i,line in enumerate(lines):
                p=line.strip().split()
                if p and p[0]=='import':
                    require(len(p)==2,'bad import shape')
                    target=posixpath.normpath(posixpath.join(posixpath.dirname(u['core']),p[1]))
                    require(target=='$RUN_ROOT/tree/'+PROVIDER,'unknown original provider target')
                    chosen='$RUN_ROOT/scripted/'+g['script']['id']+'/provider.vive'
                    after='import '+posixpath.relpath(chosen,posixpath.dirname(g['path']))+'\n'
                    changed.append(dict(line=i,before=line,after=after,target=target,chosen=chosen));lines[i]=after
            require(len(changed)==1,'projection import count differs')
            same(files[g['path']],''.join(lines),'projected non-import body changed')
            same(files[g['path'].replace('client.vive','inputs.json')],canonical(dict(row_ids=[r['id'] for r in g['rows']],inputs=[r['inputs'] for r in g['rows']]))+'\n','input-only tape differs')
            projections.append(dict(original=u['core'],path=g['path'],replacement=chosen,provider='$RUN_ROOT/tree/'+PROVIDER,changes=changed,unit=u['id'],source_emission=False))
    same(data['projections'],projections,'projection receipt inventory differs')
    # Immutable source/helper objects; historical inspection imports nothing.
    input_sequence=[(SOURCE,p) for p in HELPERS]+[(BASE,OLD+'legacy/candidate.vive'),(BASE,OLD+'legacy/observations.json'),
        (BASE,PROVIDER),(MANUAL,HERE+'control.vive'),(BOUNDARY,HERE+'boundaries/cases.json')]+[(SOURCE,HERE+'observer.c'),(SOURCE,OLD+'observer.c')]+[(ADAPTER,p) for p in ADAPTER_INPUTS]
    same(data['source_inputs'],[dict(path=p,revision=rev,blob=blob(rev,p),text=frozen(rev,p)) for rev,p in input_sequence],'source input bytes/object authority differs')
    same(data['helper_objects'],{p:blob(SOURCE,p) for p in HELPERS},'helper object binding differs')
    same(data['source_objects'],{p:blob(SOURCE,p) for p in DEPS if p not in INITIALIZERS},'source tree object binding differs')
    editorial=['core/spec/SPEC.html','core/spec/SPEC.md']
    same(git('diff','--name-only',CORE,SOURCE,'--','core').splitlines(),editorial,'Core implementation delta appeared')
    same(data['reviewed_core_editorial_delta'],[dict(path=p,before=blob(CORE,p),after=blob(SOURCE,p),diff=git('diff',CORE,SOURCE,'--',p)) for p in editorial],'Core source review differs')
    # Exact ordered Git operations including all per-actor guards.
    setup=[('check-ignore',data['artifacts_relative']),('diff','--name-only',CORE,SOURCE,'--','core')]
    for p in editorial:setup += [('rev-parse',CORE+':'+p),('rev-parse',SOURCE+':'+p),('diff',CORE,SOURCE,'--',p)]
    for p in HELPERS:setup += [('show',SOURCE+':'+p),('rev-parse',SOURCE+':'+p)]
    setup += [('rev-parse',SOURCE+':'+p) for p in DEPS if p not in INITIALIZERS]
    for rev,p in input_sequence[len(HELPERS):]:setup += [('show',rev+':'+p),('rev-parse',rev+':'+p)]
    setup += [('rev-parse',CORE+':core')]
    wanted_phases=['initial',*[phase+':'+s['label'] for s in plan[:profile['commands']] for phase in ('before','after')],'final']
    same([g['phase'] for g in data['guards']],wanted_phases,'guard coverage/order differs')
    gitrows=data['git_commands'];at=0
    def gitrow(args,expected=None):
        nonlocal at
        row=gitrows[at];at+=1
        if expected is None:expected=normalize(git(*args))
        same(row,dict(argv=['git',*args],cwd='$VIVE_ROOT',timeout=30,outcome='completed',returncode=0,stdout=expected,stderr=''),'ordered raw Git row differs '+str(at))
    for i,g in enumerate(data['guards']):
        same((g['first'],g['last']),(at,at+2),'guard position differs')
        gitrow(('rev-parse','HEAD'),SOURCE+'\n');gitrow(('status','--porcelain','--',*DEPS),'')
        gitrow(('status','--porcelain','--',HERE),'')
        if i==0:
            for args in setup:gitrow(args)
    same(at,len(gitrows),'uncovered Git row')
    same(data['guards'][0]['protected'],0,'initial guard fabricated protection')
    protected=len(set(p for _,p in input_sequence))+24+1
    protection=[0]
    for spec in plan[:profile['commands']]:
        if spec.get('project'):protected+=2
        protection.extend([protected,protected])
        if spec['kind']=='emit':protected+=2
        if spec['kind']=='export':protected+=1
    protection.append(protected)
    same([g['protected'] for g in data['guards']],protection,'per-actor protected-file counts differ')
    same(protected,len(set(p for _,p in input_sequence))+152+1,'final guard protection differs')
    # Prerequisite source copies, build provenance and actual tool identities.
    prerequisite=decode(files['$RUN_ROOT/prerequisites/adapters-report.json'])
    same((prerequisite['source_revision'],prerequisite['actual_core_tools_built_from'],prerequisite['status'],prerequisite['failures']),
        (ADAPTER,CORE,'passed-direct-raw-leaf-controls',[]),'wrong separate adapter prerequisite')
    for p in ADAPTER_INPUTS:same(prerequisite['inputs'][p],frozen(ADAPTER,p),'adapter source copy changed')
    require(len(prerequisite['commands'])==65 and len(prerequisite['observations'])==34,'adapter prerequisite coverage differs')
    build=decode(files['$RUN_ROOT/prerequisites/build-source.json'])
    same((build['status'],build['actual_core_tools_built_from'],build['core_tree']),('built',CORE,blob(CORE,'core')),'wrong actual build record')
    same(files['$RUN_ROOT/prerequisites/build.log'],'Build completed successfully.\n','actual build log differs')
    for name,facts in data['tool_files'].items():
        require(type(facts) is list and len(facts)==5 and all(type(n) is int and n>=0 for n in facts)
            and facts[2]>0 and facts[4]==0o755,'malformed recorded historical tool identity '+name)
        same(data['primary_tool_baseline']['tool_files'][name],facts,'recorded primary tool identity differs')
    # Independent finite artifact inventory, including no map for manual Core.
    inventory=set(['$RUN_ROOT/source/source.vive','$RUN_ROOT/tree/'+PROVIDER,'$RUN_ROOT/tree/'+HERE+'control.vive',
        '$RUN_ROOT/fixtures/original20.json','$RUN_ROOT/fixtures/boundaries36.json',
        '$RUN_ROOT/prerequisites/adapters-report.json','$RUN_ROOT/prerequisites/build-source.json','$RUN_ROOT/prerequisites/build.log',
        '$RUN_ROOT/tree/'+HERE+'observer.c','$RUN_ROOT/tree/'+OLD+'observer.c'])
    inventory.update('$RUN_ROOT/scripted/'+s['id']+'/provider.vive' for s in scripts.values())
    for u in units:
        inventory.add(u['location']+'/generated.c')
        if u['treatment']!='manual':inventory.update([u['core'],u['location']+'/source-map.json'])
        for g in u['groups']:inventory.update([g['path'],g['path'].replace('client.vive','inputs.json')])
    same(sorted(files),sorted(inventory),'unexpected/omitted retained physical product')
    physical_files=set()
    for p in out.rglob('*'):
        info=p.lstat();require(p.resolve()==p and not p.is_symlink(),'redirected output path')
        if stat.S_ISDIR(info.st_mode):continue
        require(stat.S_ISREG(info.st_mode),'nonregular output path');physical_files.add('$RUN_ROOT/'+p.relative_to(out).as_posix())
    same(sorted(physical_files),sorted(inventory|{'$RUN_ROOT/report.json'}),'unexpected output file/residue')
    for row in data['files']:
        p=physical(row['path'],out);info=p.lstat()
        require(stat.S_IMODE(info.st_mode)==0o644 and row['mode']=='0644','retained file mode changed')
        same(normalize(p.read_text()),row['text'],'retained physical file bytes differ '+row['path'])
    expected_retire=[]
    for spec in plan[:profile['commands']]:
        if spec['kind']=='native' and spec['retire']:
            expected_retire.append((spec['binary'],spec['label']))
    if not full:expected_retire[-1]=(expected_retire[-1][0],'failure-finalization')
    same([(x['path'],x['after']) for x in data['cleanup']],expected_retire,'retirement coverage/order differs')
    require(len(data['cleanup'])==profile['builds'],'wrong retired count')
    for row in data['cleanup']:
        require(row['removed'] is True and row['absent'] is True and row['consumers']==[],'incomplete output retirement')
        require(all(type(row[k]) is int and row[k]>0 for k in ('bytes','allocated_bytes')),'missing retirement size')
        require(all(x['identity']=='cmdline-fallback' and x['matched'] is False and type(x['pid']) is int for x in row['process_inspections']),'uninspectable/active retirement candidate')
        require(not physical(row['path'],out).exists() and not physical(row['path'],out).is_symlink(),'retired executable remains')
    same(data['recovered_bytes'],sum(x['bytes'] for x in data['cleanup']),'logical cleanup total differs')
    same(data['recovered_allocated_bytes'],sum(x['allocated_bytes'] for x in data['cleanup']),'allocated cleanup total differs')
    same({k:counts[k] for k in ('Reference','Reference_observations','native','build','export','grant-denial','emit')},
        dict(Reference=57,Reference_observations=168,native=profile['native'],build=profile['builds'],export=6,**{'grant-denial':12,'emit':4}),'actual complete finite coverage differs')
    unrun=plan[len(commands):]
    if full:same(unrun,[],'unrun tail cannot qualify')
    else:same(Counter(s['kind'] for s in unrun),Counter(native=38,build=2,admit=1,snapshot=1),'original unrun tail changed')
    return dict(status='read-historical-complete-finite-diagnostic' if full else 'read-historical-failed-prefix-not-qualified',source_revision=SOURCE,core_tools_built_from=CORE,
        report_bytes=report.stat().st_size,commands=len(commands),validated_stages=len(data['validated_stages']),
        completed_but_not_validated_last_actor=None if full else plan[profile['validated']]['label'],
        planned_commands=len(plan),git_operations=len(gitrows),guards=len(data['guards']),
        frozen_original_histories=20,informed_boundaries=36,Reference_batches=57,Reference_observations=168,native_observations=profile['native'],
        actual_exports=6,grant_denials=12,Source_emissions=4,actual_Source_maps=4,manual_Source_maps=0,checked_snapshots=counts['snapshot'],
        retained_files=152,total_physical_files=len(physical_files),raw_leaf_providers=14,reversible_projections=57,retired_outputs=profile['builds'],
        recovered_logical_bytes=data['recovered_bytes'],recovered_allocated_bytes=data['recovered_allocated_bytes'],first_failure=data['first_failure'],
        inspection_retries=len(data.get('retirement_inspection_retries',[])),unrun_commands=len(unrun),unrun_kinds=dict(Counter(s['kind'] for s in unrun)),
        unrun_labels=[x['label'] for x in unrun],tool_calls='read-only Git and Python stdlib only; no producer/helper or target imports',
        original_repository_basis=str(origin_root),original_artifacts_relative=original_relative,
        historical_tool_continuity='recorded provenance only; currently installed tool inode equality is not required or asserted',
        limitations=['Only exact historical01failed/02complete profiles are supported; the failed first campaign is not relabeled.',
            'Existing adapter prerequisite is source/receipt-bound and previously independently audited; this audit does not rerun its targets.',
            'Reference scripted words are not native FILE identity; C/OS/observer adapters and recorded build provenance remain trusted.',
            'Finite guarded-word protocol retains an explicit static nominal/refinement delta; no full static equivalence, performance, size, token or whole-agent gain.'])


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--report',type=Path,required=True,help='original report.json inside --artifacts')
    p.add_argument('--artifacts',type=Path,required=True,help='exact original152-file retained tree plus report.json')
    p.add_argument('--origin-root',type=Path,default=ROOT,help='original canonical producer repository path; default current Git root')
    args=p.parse_args()
    print(json.dumps(audit(args.report,args.artifacts,args.origin_root),indent=2,sort_keys=True));return 0


if __name__=='__main__':raise SystemExit(main())
