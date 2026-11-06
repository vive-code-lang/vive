#!/usr/bin/env python3
"""Read the exact historical7db negative-policy receipt without target execution.

--artifacts is the original42-file tree; --origin-root is the ORIGINAL canonical
producer repository path, used only to normalize original physical raw paths.
Current Git, restored artifacts and original path basis remain separate. No files
are rewritten, no producer/helper is imported and old installed tools are unused.
"""
from collections import Counter
import json
import os
from pathlib import Path
import posixpath
import re
import stat
import subprocess
import argparse
# Public location is surface/authoring/count-resource/negative/audit.py (depth4).
# Marker discovery also permits this private review draft without changing Git basis.
ROOT=next(p for p in Path(__file__).resolve().parents if (p/'AGENTS.md').is_file() and (p/'.git').exists())
SOURCE='7db7139b0346f017f6c5379308fd6be5705087f4'
CORE='a603557438004418a81ffba1eeaae8262180434d'
BASE='7a9aa1b858579e54110695b1252e3bf868365551'
MANUAL='0f01694437f9d7fc911b1e63668ede235fd0d37d'
BOUNDARY='4ae304636052fab711414f4c5d3c43a6e1f46b68'
NEGATIVE='2e1612225e37856cf3be95051556a7a3e5f1dfe6'
FIRST='bd58a0b157e494219f2908d8eb313edf516a491e'
POSITIVE='5547f9ec7bb32d73e44555c4425b119719c7271f'
ADAPTER='5d082c9142a4f1dfafbf8233c9741bfcb844e050'
OLD='surface/tests/resources/count-iteration/'
HERE='surface/authoring/count-resource/'
NEG=HERE+'negative/'
PROVIDER=OLD+'preserved/provider.vive'
INITIALIZERS=[p+'/__init__.py' for p in ('surface','surface/tests','surface/tests/cross_layer','surface/tests/resources','surface/tests/resources/count-iteration')]
DEPS=['core','surface/compiler','surface/tools','surface/vive',OLD.rstrip('/'),'surface/tests/results/Reference.lean','surface/tests/cross_layer/processes.py',*INITIALIZERS]
HELPERS=[NEG+'runtime.py',HERE+'runtime.py',OLD+'runtime.py',OLD+'contract.py',OLD+'reference.py','surface/tests/cross_layer/processes.py','surface/tests/results/Reference.lean',HERE+'adapters.py']
MODES={'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']}
SIGNATURES={'raw_open':'in handle?:word data?:word ok handle data err data','raw_read':'in handle:word data?:word ok handle data err handle data','raw_close':'in handle:word data?:word ok data err data'}
_CACHE={}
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

def git(*args):
    require(args[0] in ('show','rev-parse','diff','check-ignore','ls-tree'),'non-read-only Git request')
    if args not in _CACHE:
        p=subprocess.run(['git',*args],cwd=ROOT,capture_output=True,timeout=30)
        require(p.returncode==0 and not p.stderr,'Git source read failed: '+repr(args))
        _CACHE[args]=p.stdout.decode('utf-8')
    return _CACHE[args]

def blob(revision,path):return git('rev-parse',revision+':'+path).strip()

def frozen(revision,path):return git('show',revision+':'+path)

def norm(text,out):return str(text).replace(str(out),'$RUN_ROOT').replace(str(ROOT),'$VIVE_ROOT')

def physical(label,out):return Path(label.replace('$RUN_ROOT',str(out)).replace('$VIVE_ROOT',str(ROOT)))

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


def audit(report,artifacts,origin_root):
    report=report.absolute();out=artifacts.absolute()
    require(origin_root.is_absolute() and str(origin_root)==posixpath.normpath(str(origin_root)) and '..' not in origin_root.parts,'use the original canonical absolute repository basis')
    require(out.resolve()==out and out.is_dir() and not out.is_symlink(),'redirected retained artifact tree')
    require(report==out/'report.json' and report.resolve()==report and not report.is_symlink(),'report must be original retained tree report.json')
    r=decode(report.read_text())
    relative='.local/object-model-research/count-resource-cost-negative-runtime-01'
    same(r['artifacts_relative'],relative,'unsupported original artifact identity')
    def normalize(value):
        return str(value).replace(str(origin_root/relative),'$RUN_ROOT').replace(str(origin_root),'$VIVE_ROOT')
    same((r['source_revision'],r['core_tools_built_from'],r['status']),
        (SOURCE,CORE,'passed-informed-owner-count-six-wrong-policies'),'wrong exact negative receipt')
    require(r['failures']==[] and r['first_failure'] is None and r['remaining_outputs']==[] and r['retirement_inspection_retries']==[],'failure/retry/remaining outputs')
    same((r['Source_emissions'],r['counts_executed']),(0,False),'scope changed')
    files={f['path']:f['text'] for f in r['files']};require(len(files)==len(r['files'])==41,'artifact count changed')
    policies=decode(frozen(NEGATIVE,NEG+'policy.json'))['cases'];abi=decode(frozen(NEGATIVE,NEG+'abi.json'))
    refusals=decode(frozen(NEGATIVE,NEG+'refusals.json'))['cases']
    require(len(policies)==6 and len(refusals)==6,'frozen negative count changed')
    old={x['id']:x for x in decode(frozen(BASE,OLD+'legacy/observations.json'))['cases']}
    additions={x['id']:x for x in decode(frozen(BOUNDARY,HERE+'boundaries/cases.json'))['cases']}
    provider='$RUN_ROOT/tree/'+PROVIDER;manual='$RUN_ROOT/tree/'+HERE+'control.vive';badabi='$RUN_ROOT/tree/'+abi['path']
    same(files[provider],frozen(BASE,PROVIDER),'provider bytes changed');same(files[manual],frozen(MANUAL,HERE+'control.vive'),'manual bytes changed')
    same(files[badabi],frozen(NEGATIVE,abi['path']),'ABI counterfeit bytes changed')
    same(files['$RUN_ROOT/fixtures/original20.json'],frozen(BASE,OLD+'legacy/observations.json'),'old20 changed')
    same(files['$RUN_ROOT/fixtures/boundaries36.json'],frozen(BOUNDARY,HERE+'boundaries/cases.json'),'informed36 changed')
    for p in (HERE+'observer.c',OLD+'observer.c'):same(files['$RUN_ROOT/tree/'+p],frozen(SOURCE,p),'observer bytes changed')
    units=[];scripts={};raw=[];projections=[]
    for p in policies:
        row=(old if p['literal_packet']=='legacy' else additions)[p['original_row']]
        same((row['entry'],row['inputs']),(p['entry'],p['inputs']),'wrong original literal selection')
        correct_ref=dict(inputs=row['inputs'],**row['expected_public']);correct_native=original_native(row) if p['literal_packet']=='legacy' else row['expected_native']
        require(canonical(correct_ref)!=canonical(p['expected_Reference_wrong']) and canonical(correct_native)!=canonical(p['expected_native_wrong']),'mutation does not distinguish original')
        body=frozen(MANUAL,HERE+'control.vive');require(body.count(p['before'])==1,'mutation instruction anchor not unique')
        body=body.replace(p['before'],p['after']);rel=p['import_relocation'];require(body.count(rel['before'])==1,'import anchor not unique')
        body=body.replace(rel['before'],rel['after']);same(body,frozen(NEGATIVE,p['path']),'frozen edit differs')
        path='$RUN_ROOT/tree/'+p['path'];same(files[path],body,'physical policy differs')
        key=canonical(row['provider'])
        if key not in scripts:
            label=f'provider-{len(scripts):02}';script_path='$RUN_ROOT/scripted/'+label+'/provider.vive'
            text,changes=scripted_provider(frozen(BASE,PROVIDER),row['provider']);same(files[script_path],text,'scripted provider differs')
            scripts[key]=dict(id=label,path=script_path);raw.append(dict(id=label,path=script_path,original=provider,controls=row['provider'],changes=changes))
        script=scripts[key];projected='$RUN_ROOT/reference/'+p['id']+'/client.vive';lines=body.splitlines(keepends=True);changes=[]
        for i,line in enumerate(lines):
            bits=line.split()
            if bits and bits[0]=='import':
                target=posixpath.normpath(posixpath.join(posixpath.dirname(path),bits[1]));same(target,provider,'wrong concrete native import')
                after='import '+posixpath.relpath(script['path'],posixpath.dirname(projected))+'\n'
                changes.append(dict(line=i,before=line,after=after,target=target,chosen=script['path']));lines[i]=after
        require(len(changes)==1,'not one import-only projection');same(files[projected],''.join(lines),'projection body/target changed')
        same(files[projected.replace('client.vive','inputs.json')],canonical(dict(row_id=row['id'],inputs=row['inputs']))+'\n','input tape changed')
        projections.append(dict(original=path,path=projected,provider=provider,replacement=script['path'],changes=changes,source_emission=False,policy=p['id']))
        units.append(dict(id=p['id'],path=path,projection=projected,row=row,entry=p['entry'],policy=p,correct_ref=correct_ref,correct_native=correct_native))
    same(r['raw_leaf_projections'],raw,'raw leaf records changed');same(r['projections'],projections,'projection records changed')
    require(len(scripts)==4,'provider grouping changed')
    # Independently enumerate every actual command; no producer plan imported.
    expected=[];tools=r['tools'];core='$VIVE_ROOT/core/.lake/build/bin/'
    def add(label,kind,argv,**facts):expected.append(dict(label=label,kind=kind,argv=argv,**facts))
    def snap(label,path,subject,**facts):
        add(label+'-check','admit',[core+'vive','check',path],path=path,subject=subject,**facts)
        add(label+'-snapshot','snapshot',[core+'declarations','--snapshot',path],path=path,subject=subject,**facts)
    add('lean-version','lean-version',[tools['lake'],'env','lean','--version'],cwd='$VIVE_ROOT/core')
    add('cc-version','cc-version',[tools['cc'],'--version']);snap('positive-manual',manual,'positive');snap('ABI-counterfeit',badabi,'ABI-counterfeit');snap('provider-before',provider,'provider')
    for s in scripts.values():snap(s['id'],s['path'],'script')
    for u in units:
        label=u['id'];location='$RUN_ROOT/units/'+label
        snap(label,u['path'],'policy',unit=label);snap(label+'-projection',u['projection'],'projection',unit=label,project=True)
        add(label+'-Reference','Reference',[tools['lake'],'env','lean','--run','$VIVE_ROOT/surface/tests/results/Reference.lean',u['projection'],u['entry'],','.join(map(str,u['row']['inputs']))],cwd='$VIVE_ROOT/core',unit=label)
        argv=[core+'nativeC','export',u['path'],u['entry'],'vive_loop']
        add(label+'-missing-grant','grant-denial',argv,unit=label);add(label+'-wrong-grant','grant-denial',[*argv,'--trust-foreign-module',u['path']],unit=label)
        add(label+'-export','export',[*argv,'--trust-foreign-module',provider],unit=label)
        for mode,flags in MODES.items():
            binary=location+'/'+mode+'.bin'
            add(label+'-'+mode+'-build','build',[tools['cc'],'-std=c11',*flags,'-DVIVE_OBSERVER_REPORT','-I','$VIVE_ROOT/core/runtime',location+'/generated.c','$RUN_ROOT/tree/'+HERE+'observer.c','-o',binary],unit=label,binary=binary)
            add(label+'-'+mode+'-native','native',[binary,*map(str,native_argv(u['row']))],unit=label,binary=binary)
    snap('provider-after',provider,'provider-after');require(len(expected)==102,'actor count changed')
    same(r['planned_actors'],expected,'declared plan differs');same(r['validated_stages'],[s['label'] for s in expected],'unvalidated stage')
    require(len(r['commands'])==102,'missing actual command');u_by_id={u['id']:u for u in units};observations=[];interfaces={};provider_interface=None;bad_snapshot=None
    counts=Counter()
    for spec,c in zip(expected,r['commands']):
        for k,v in dict(label=spec['label'],kind=spec['kind'],argv=spec['argv'],cwd=spec.get('cwd','$VIVE_ROOT'),timeout=300 if spec['kind'] in ('build','Reference') else 180,
            launcher_argv=[tools['python'],'$VIVE_ROOT/'+HERE+'runtime.py','--_exec',*spec['argv']]).items():same(c[k],v,'actual actor identity changed '+spec['label'])
        require(c['outcome']=='completed' and type(c['returncode']) is int and type(c['stdout']) is str and type(c['stderr']) is str,'incomplete actor')
        denial=spec['kind']=='grant-denial';require(c['returncode']==(1 if denial else 0),'process failure')
        require(not c['stdout'] and 'requires host trust' in c['stderr'] if denial else not c['stderr'],'wrong command stream')
        counts[spec['kind']]+=1;u=u_by_id.get(spec.get('unit'));text=c['stdout']
        if spec['kind']=='snapshot':
            x=decode(text);same((x['entry'],x['version']),(spec['path'],1),'snapshot identity changed');same(x['sources'],closure(spec['path'],files),'checked closure changed')
            subject=spec['subject']
            if subject in ('positive','policy','projection'):
                for e in ('run','early'):check_abi(x['interface'],dict(treatment='manual',entry=e))
            if subject=='policy':interfaces[u['id']]=x['interface']
            elif subject=='projection':same(x['interface'],interfaces[u['id']],'projected metadata changed')
            elif subject=='provider':provider_interface=x['interface']
            elif subject in ('script','provider-after'):same(x['interface'],provider_interface,'provider public metadata changed')
            elif subject=='ABI-counterfeit':bad_snapshot=x['interface']
        elif spec['kind']=='Reference':
            actual=decode(text);same(actual,u['policy']['expected_Reference_wrong'],'wrong-policy Reference answer differs');require(canonical(actual)!=canonical(u['correct_ref']),'wrong policy passed original')
            observations.append(dict(backend='Reference',policy=u['id'],original_row=u['row']['id'],actual=actual,original=u['correct_ref'],original_rejected=True))
        elif spec['kind']=='native':
            actual=decode(text);same(actual,u['policy']['expected_native_wrong'],'wrong-policy physical answer differs');require(canonical(actual)!=canonical(u['correct_native']),'wrong native passed original')
            observations.append(dict(backend='native',policy=u['id'],mode=Path(spec['binary']).stem,original_row=u['row']['id'],actual=actual,original=u['correct_native'],original_rejected=True))
        elif spec['kind']=='export':check_c(text);same(files['$RUN_ROOT/units/'+u['id']+'/generated.c'],text,'retained C stream differs')
        elif spec['kind']=='admit':require(text.startswith('checked '),'real admission absent')
        elif spec['kind']=='build':same(text,'','compiler stdout not empty')
    same(r['observations'],observations,'wrong/original observation records changed')
    # Actual admitted ABI counterfeit has a mismatched public error mask; no export exists.
    for e in ('run','early'):
        subject=next(p for p in bad_snapshot['procedures'] if p['name']==e)
        require(subject['formals'][3]['err'] is True,'selected tag is not live on err')
        require(subject['formals'][3]['entry'] is False and subject['formals'][3]['ok'] is True,'wrong counterfeit liveness')
        try:check_abi(bad_snapshot,dict(treatment='manual',entry=e))
        except ValueError as exc:require('Core ABI word masks changed' in str(exc),'unrelated ABI countercheck refusal')
        else:raise ValueError('admitted counterfeit accepted by independent ABI contract')
    same(r['ABI_rejections'],[dict(entry=e,validator=HERE+'runtime.py:check_manual_abi',diagnostic='manual masks/types changed',admitted=True,exported=False) for e in ('run','early')],'actual ABI validation records changed')
    same(frozen(SOURCE,HERE+'runtime.py'),frozen(POSITIVE,HERE+'runtime.py'),'actual public ABI validator source changed')
    require(all(badabi not in c['argv'] for c in r['commands'] if c['kind'] in ('export','build','native')),'bad ABI was rendered or run')
    # Every source binding is a real Git blob, with a complete frozen negative file inventory.
    require(len(r['source_inputs'])==44 and len({(x['revision'],x['path']) for x in r['source_inputs']})==44,'source input inventory changed')
    for row in r['source_inputs']:same(row,dict(path=row['path'],revision=row['revision'],blob=blob(row['revision'],row['path']),text=frozen(row['revision'],row['path'])),'source/blob mismatch')
    same(r['helper_inventory'],HELPERS,'helper inventory changed');same(r['helper_objects'],{p:blob(SOURCE,p) for p in HELPERS},'helper objects changed')
    same(r['source_objects'],{p:blob(SOURCE,p) for p in [*[x for x in DEPS if x not in INITIALIZERS],HERE.rstrip('/')]},'source tree objects changed')
    expected_paths={p for p in git('ls-tree','-r','--name-only',NEGATIVE,'--',NEG).splitlines() if Path(p).suffix in ('.py','.json','.vive','.md')}
    same(sorted(x['path'] for x in r['source_inputs'] if x['revision']==NEGATIVE),sorted(expected_paths),'frozen negative source inventory incomplete')
    adapter_inputs=[HERE+n for n in ('adapters.py','observer.c','adapter-probe.c','adapter-probe.vive.inc','adapter-cases.json','adapter-fault-mapping.json','qualify_adapters.py')]+[OLD+n for n in ('reference.py','observer.c','preserved/provider.vive')]+['surface/tests/results/Reference.lean','surface/tests/cross_layer/processes.py']
    required_inputs={(SOURCE,p) for p in [*HELPERS,HERE+'observer.c',OLD+'observer.c']}|{(BASE,PROVIDER),(BASE,OLD+'legacy/observations.json'),(MANUAL,HERE+'control.vive'),(BOUNDARY,HERE+'boundaries/cases.json')}|{(NEGATIVE,p) for p in expected_paths}|{(ADAPTER,p) for p in adapter_inputs}
    same(sorted((x['revision'],x['path']) for x in r['source_inputs']),sorted(required_inputs),'complete source input authority inventory changed')
    same(git('diff','--name-only',CORE,SOURCE,'--','core').splitlines(),['core/spec/SPEC.html','core/spec/SPEC.md'],'Core implementation changed')
    # Check every Git record and its exact guard positions. Setup rows are independently source-bound.
    phases=['initial',*[p+':'+s['label'] for s in expected for p in ('before','after')],'final']
    same([g['phase'] for g in r['guards']],phases,'guard order changed');require(len(r['git_commands'])==744,'Git count changed')
    claimed=set()
    for g in r['guards']:
        require(g['last']==g['first']+2,'bad guard positions')
        intended=[(['git','rev-parse','HEAD'],SOURCE+'\n'),(['git','status','--porcelain','--',*DEPS],''),(['git','status','--porcelain','--',HERE],'')]
        for i,(argv,stdout) in enumerate(intended):
            index=g['first']+i;require(index not in claimed,'overlapping Git guard');claimed.add(index)
            same(r['git_commands'][index],dict(argv=argv,cwd='$VIVE_ROOT',timeout=30,outcome='completed',returncode=0,stdout=stdout,stderr=''),'guard Git row changed')
    setup=[(i,x) for i,x in enumerate(r['git_commands']) if i not in claimed];same([i for i,_ in setup],list(range(3,129)),'setup Git execution coordinates changed')
    for i,x in setup:
        argv=x['argv'];require(argv[0]=='git' and argv[1] in ('show','rev-parse','diff','ls-tree','check-ignore'),'unknown setup Git operation')
        same(x,dict(argv=argv,cwd='$VIVE_ROOT',timeout=30,outcome='completed',returncode=0,stdout=normalize(git(*argv[1:])),stderr=''),'setup Git stream differs')
    same(r['guards'][0]['protected'],0,'initial protection changed');protected=61;protection=[0]
    for spec in expected:
        if spec.get('project') and spec['kind']=='admit':protected+=2
        protection += [protected,protected]
        if spec['kind']=='export':protected+=1
    protection.append(protected);same([g['protected'] for g in r['guards']],protection,'protected count progression changed')
    # Prior first parse failure and14 static controls are preserved, not counted as fresh targets.
    prior=decode(files['$RUN_ROOT/prerequisites/first-static-failure.json']);static=decode(files['$RUN_ROOT/prerequisites/static-passed.json'])
    same((prior['source_revision'],prior['status'],len(prior['commands'])),(FIRST,'failed-negative-admission-controls',7),'wrong first static failure')
    require(prior['failures'] and prior['commands'][-1]['returncode']==1,'first parse failure lost')
    same((static['source_revision'],static['status'],static['failures']),
        (NEGATIVE,'passed-negative-admission-controls-policy-behavior-unrun',[]),'wrong static prerequisite')
    same(sorted(static['inputs']),sorted(expected_paths),'static input inventory changed')
    for p in expected_paths:same(static['inputs'][p],frozen(NEGATIVE,p),'static input changed')
    same([c['label'] for c in static['commands']],[*[p['id'] for p in policies],*[x['id'] for x in refusals],'ABI-counterfeit-admit','ABI-counterfeit-snapshot'],'static14 actor order changed')
    for c,p in zip(static['commands'][:6],policies):
        same(c['argv'],['$VIVE_ROOT/core/.lake/build/bin/vive','check','$VIVE_ROOT/'+p['path']],'static policy argv changed');require(c['returncode']==0 and not c['stderr'],'static admission failed')
    for c,p in zip(static['commands'][6:12],refusals):
        same(c['argv'],['$VIVE_ROOT/core/.lake/build/bin/vive','check','$VIVE_ROOT/'+p['path']],'static refusal argv changed');require(c['returncode']==1 and not c['stdout'] and p['expected_diagnostic_fragment'] in c['stderr'],'unrelated static refusal')
    baseline=decode(files['$RUN_ROOT/prerequisites/complete56-baseline.json'])
    same((baseline['source_revision'],baseline['status'],baseline['first_failure'],baseline['failures']),(POSITIVE,'passed-informed-owner-count-two-export-56',None,[]),'wrong complete baseline')
    require(len(baseline['commands'])==763 and len(baseline['cleanup'])==18,'incomplete baseline');same(r['baseline_prerequisite']['source_revision'],POSITIVE,'baseline metadata changed')
    # Exact retained original file tree, modes, payloads, cleanup receipts and absence.
    inventory={provider,manual,badabi,'$RUN_ROOT/fixtures/original20.json','$RUN_ROOT/fixtures/boundaries36.json',
        '$RUN_ROOT/tree/'+HERE+'observer.c','$RUN_ROOT/tree/'+OLD+'observer.c'}
    inventory.update('$RUN_ROOT/tree/'+p['path'] for p in policies)
    inventory.update(x['path'] for x in scripts.values())
    inventory.update('$RUN_ROOT/prerequisites/'+n for n in ('first-static-failure.json','static-passed.json','adapters-report.json','build-source.json','build.log','complete56-baseline.json'))
    for u in units:inventory.update([u['projection'],u['projection'].replace('client.vive','inputs.json'),'$RUN_ROOT/units/'+u['id']+'/generated.c'])
    same(sorted(files),sorted(inventory),'independent41-file inventory differs')
    require(not any(x.endswith('source-map.json') or '/source/' in x for x in files),'fake Source products/maps in manual-only gate')
    build=decode(files['$RUN_ROOT/prerequisites/build-source.json'])
    same((build['status'],build['actual_core_tools_built_from'],build['core_tree']),('built',CORE,blob(CORE,'core')),'wrong actual build provenance')
    same(files['$RUN_ROOT/prerequisites/build.log'],'Build completed successfully.\n','build log changed')
    adapter=decode(files['$RUN_ROOT/prerequisites/adapters-report.json'])
    same((adapter['source_revision'],adapter['actual_core_tools_built_from'],adapter['status']),(ADAPTER,CORE,'passed-direct-raw-leaf-controls'),'adapter prerequisite changed')
    for path in adapter_inputs:same(adapter['inputs'][path],frozen(ADAPTER,path),'adapter source binding changed')
    same(r['tools'],dict(python='/usr/sbin/python3',lake='$VIVE_ROOT/.local/spec-tools/lean-4.19.0-linux/bin/lake',cc='/usr/sbin/clang'),'historical tool argv identity differs')
    expected_tools=[*r['tools'].values(),*['$VIVE_ROOT/core/.lake/build/bin/'+n for n in ('vive','declarations','nativeC')]]
    same(sorted(r['tool_files']),sorted(expected_tools),'historical tool inventory incomplete')
    same((r['primary_tool_baseline']['source_revision'],r['primary_tool_baseline']['core_tools_built_from']),
        ('df1622d504fb864ca6b897398e3be3e5f260bbe6',CORE),'original primary provenance differs')
    for name,facts in r['tool_files'].items():
        same(r['primary_tool_baseline']['tool_files'][name],facts,'primary continuity record changed')
        require(type(facts) is list and len(facts)==5 and all(type(n) is int and n>=0 for n in facts)
            and facts[2]>0 and facts[4]==0o755,'malformed recorded historical tool identity')
    physicals=set()
    for p in out.rglob('*'):
        info=p.lstat();require(p.resolve()==p and not p.is_symlink(),'redirected artifact')
        if stat.S_ISDIR(info.st_mode):continue
        require(stat.S_ISREG(info.st_mode),'nonregular artifact');physicals.add('$RUN_ROOT/'+p.relative_to(out).as_posix())
    same(sorted(physicals),sorted([*files,'$RUN_ROOT/report.json']),'extra or omitted physical file')
    for f in r['files']:
        p=physical(f['path'],out);require(stat.S_IMODE(p.lstat().st_mode)==0o644 and f['mode']=='0644','file mode changed');same(normalize(p.read_text()),f['text'],'physical payload differs')
    same([(x['path'],x['after']) for x in r['cleanup']],[(s['binary'],s['label']) for s in expected if s['kind']=='native'],'retirement not immediately after last observation')
    require(len(r['cleanup'])==18,'missing output retirements')
    for x in r['cleanup']:
        require(x['removed'] is True and x['absent'] is True and x['consumers']==[] and x['bytes']>0 and x['allocated_bytes']>0,'incomplete retirement')
        require(not physical(x['path'],out).exists() and not physical(x['path'],out).is_symlink(),'retired binary remains')
    same(r['recovered_allocated_bytes'],sum(x['allocated_bytes'] for x in r['cleanup']),'cleanup bytes changed')
    same(r['recovered_bytes'],sum(x['bytes'] for x in r['cleanup']),'logical bytes changed')
    return dict(status='independently-audited-six-informed-wrong-policies',source_revision=SOURCE,core_tools_built_from=CORE,
        commands=len(expected),Git_operations=744,guards=206,Reference=6,native=18,wrong_vs_original_streams=len(observations),
        source_emissions=0,source_maps=0,physical_files=len(physicals),retained_files=41,typed_C_exports=6,grant_denials=12,
        actual_positive_ABI_rejections=2,ABI_counterfeit_C_exports=0,scripted_providers=4,reversible_projections=6,
        retired_binaries=18,recovered_allocated_bytes=r['recovered_allocated_bytes'],recovered_logical_bytes=r['recovered_bytes'],inspection_retries=0,
        script_scope='stdlib and read-only Git only; pure audit utilities copied from independent audit, no producer/helpers/targets imported',
        original_repository_basis=str(origin_root),original_artifacts_relative=relative,
        historical_tool_continuity='recorded provenance only; currently installed tool inode equality is not required or asserted',
        limits=['Informed negative control evidence, separate from original75/45/20 and positive56.',
            'ABI validator invocation is Git/source/receipt-bound before C; not cryptographic proof of an in-process call.',
            'The six prior custody refusals and first parse failure are separately retained prerequisite evidence, not new102 commands.',
            'Scripted Reference and physical FILE/token remain distinct; no nominal-equivalence/native theorem/performance/token/size claim.'])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report',type=Path,required=True,help='original report.json inside --artifacts')
    parser.add_argument('--artifacts',type=Path,required=True,help='original42-file tree:41 retained inputs/products plus report.json')
    parser.add_argument('--origin-root',type=Path,default=ROOT,help='original canonical producer repository path; default current Git root')
    args=parser.parse_args()
    print(json.dumps(audit(args.report,args.artifacts,args.origin_root),indent=2,sort_keys=True))
    return 0


if __name__=='__main__':raise SystemExit(main())
