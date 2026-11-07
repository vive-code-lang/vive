"""Pure frozen recovery data, planning and classifiers. No subprocess/compiler."""
from copy import deepcopy
import hashlib
import json
import math
from pathlib import Path
import re

FIXTURES = 'surface/tests/context/scoped-recovery/'
SOURCE = {
    ('main','before'):'surface/tests/context/scope-origins/before.vive',
    ('main','intended'):FIXTURES+'candidate-main.vive',
    ('wrapper9-neighbor','before'):'surface/tests/context/scope-origins/after.vive',
    ('wrapper9-neighbor','intended'):FIXTURES+'candidate-wrapper9.vive',
    ('shadow-neighbor','before'):'surface/tests/context/scope-origins/shadow.vive',
    ('shadow-neighbor','intended'):FIXTURES+'candidate-shadow.vive',
}
CORE = {('main','before'):'before.vive',('main','intended'):'after.vive',
    ('wrapper9-neighbor','before'):'wrapper9-before.vive',
    ('wrapper9-neighbor','intended'):'wrapper9-after.vive',
    ('shadow-neighbor','before'):'shadow-before.vive',
    ('shadow-neighbor','intended'):'shadow-after.vive'}
MODES = {'O0':['-O0'],'O2':['-O2']}
EXPECTED = dict(Source=30,check=215,snapshot=21,denial=50,export=19,
                build=37,Reference=97,native=193)

def need(value, message):
    if not value:
        raise ValueError(message)

def equal(a,b):
    if type(a) is not type(b):
        return False
    if isinstance(a,dict):
        return a.keys()==b.keys() and all(equal(a[k],b[k]) for k in a)
    if isinstance(a,(list,tuple)):
        return len(a)==len(b) and all(equal(x,y) for x,y in zip(a,b))
    return a==b

def same(a,b,message):
    need(equal(a,b),message)

def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()

def decode(raw, *, metadata=False):
    need(type(raw) in (str,bytes) and len(raw)<=32*1024*1024,'unbounded JSON input')
    def pairs(rows):
        result={}
        for key,value in rows:
            need(key not in result,'duplicate JSON key');result[key]=value
        return result
    def bad(value):
        raise ValueError('nonfinite/fractional observation number: '+value)
    def fractional(value):
        number=float(value)
        need(metadata and math.isfinite(number),'fractional observation number')
        return number
    return json.loads(raw,object_pairs_hook=pairs,parse_float=fractional,parse_constant=bad)

def pin(value):
    need(type(value) is str and re.fullmatch('[0-9a-f]{40}',value),'full Git pin required')
    return value

def word(value):
    need(type(value) is int and 0<=value<2**64,'not an unsigned word')
    return value

def rows(packet):
    need(type(packet) is dict and type(packet.get('rows')) is list,'missing observation packet')
    result=deepcopy(packet['rows'])
    ids=['R%02d'%i for i in range(1,11)]+['N01','N02','N03','A01','A02','A03']
    same([(r['id'].split('-')[0],r['version']) for r in result],
         [(name,v) for name in ids for v in ('before','intended')],'missing/reordered manual row')
    for r in result:
        need((r['edition'],r['version']) in SOURCE and r['entry']=='run','unknown edition/entry')
        need(type(r['inputs']) is list and len(r['inputs'])==1,'input arity')
        word(r['inputs'][0]);p=r['provider']
        same(set(p),set(('bytes','open_refused','open_code','read_error_at','read_code','close_refused','close_code')),'provider keys')
        need(type(p['bytes']) is list and len(p['bytes'])<=3 and all(type(x) is int and 0<=x<=255 for x in p['bytes']),'provider bytes')
        need(all(type(p[k]) is bool for k in ('open_refused','close_refused')),'provider boolean')
        for k in ('open_code','read_code','close_code'):word(p[k])
        need(type(p['read_error_at']) is int and 0<=p['read_error_at']<=6,'read attempt limit')
        ref,native=r['expected_reference'],r['expected_native_REPORT']
        same(ref['inputs'],r['inputs'],'Reference input literal')
        need(type(ref['ok']) is bool and ref['fault'] is None,'manual Reference kind')
        same(native['ok'],ref['ok'],'manual outcome consistency')
        same(native['words'],ref['words']+[0] if ref['ok'] else [],'manual Result2 padding')
        same(native['outputs_before'],[91,92,93],'manual initial outputs')
        same(native['outputs_after'],native['words'] if ref['ok'] else [91,92,93],'manual publication')
        need(native['live']==0,'literal owner leak')
    return result

def groups(packet):
    values=rows(packet);result=[]
    for edition in ('main','wrapper9-neighbor','shadow-neighbor'):
        for version in ('before','intended'):
            selected=[r for r in values if (r['edition'],r['version'])==(edition,version)]
            for arm,style in [('Source','inline'),('Source','shared'),('Core','direct')]:
                result.append(dict(id=edition.split('-')[0]+'-'+version+'-'+style,
                    edition=edition,version=version,arm=arm,style=style,entry='surface_export' if arm=='Source' else 'run',
                    source=SOURCE[(edition,version)] if arm=='Source' else FIXTURES+'core-controls/'+CORE[(edition,version)],
                    rows=deepcopy(selected)))
    same([len(result),sum(len(g['rows']) for g in result)],[18,96],'primary unit/history count')
    return result

def actor_plan(groups):
    plan=[]
    def add(label,kind,**kw):plan.append(dict(label=label,kind=kind,**kw))
    add('provider-initial-check','check');add('provider-initial-snapshot','snapshot')
    seen=set()
    for g in groups:
        source=(g['edition'],g['version'])
        if g['arm']=='Source' and source not in seen:
            for action in ('check','full-api','selected-api'):
                add('Source-'+g['edition']+'-'+g['version']+'-'+action,'Source',group=g['id'],action=action)
            seen.add(source)
        if g['arm']=='Source':add(g['id']+'-emit','Source',group=g['id'],action='emit')
        add(g['id']+'-check','check',group=g['id']);add(g['id']+'-snapshot','snapshot',group=g['id'])
        for n,row in enumerate(g['rows'],1):
            for suffix,kind in [('provider-check','check'),('client-check','check'),('observe','Reference')]:
                add(g['id']+'-Ref-'+str(n)+'-'+suffix,kind,group=g['id'],row=n)
        for cause in (('missing','Source','importer') if g['arm']=='Source' else ('missing','importer')):
            add(g['id']+'-deny-'+cause,'denial',group=g['id'],cause=cause)
        add(g['id']+'-export','export',group=g['id'])
        for mode in MODES:
            add(g['id']+'-'+mode+'-build','build',group=g['id'],mode=mode)
            for n,row in enumerate(g['rows'],1):add(g['id']+'-'+mode+'-'+str(n),'native',group=g['id'],mode=mode,row=n)
    add('provider-final-check','check');add('provider-final-snapshot','snapshot')
    same(len(plan),652,'primary command count')
    for suffix,kind in [('check','check'),('snapshot','snapshot'),('Ref-provider-check','check'),
        ('Ref-client-check','check'),('Ref-observe','Reference'),('deny-missing','denial'),
        ('deny-importer','denial'),('export','export'),('O2-build','build'),('O2-observe','native')]:
        add('ignored-Code64-'+suffix,kind,group='ignored-Code64',row=1,mode='O2')
    same(len(plan),662,'selected command count')
    same(len({r['label'] for r in plan}),662,'duplicate actor label')
    same({k:sum(r['kind']==k for r in plan) for k in EXPECTED},EXPECTED,'actor-kind inventory')
    return plan

def native_arguments(row):
    p=row['provider'];bs=p['bytes']
    return [row['inputs'][0],0,0,*[int(p[k]) for k in ('open_refused','open_code','read_error_at','read_code','close_refused','close_code')],len(bs),*bs,*([0]*(3-len(bs)))]

def observation(kind,stdout,stderr,returncode,expected):
    need(type(returncode) is int and returncode==0 and stderr==b'','process failure is not a trap')
    if kind=='Reference':
        lines=stdout.splitlines();need(len(lines)==1,'Reference must emit one complete record')
        actual=decode(lines[0])
    else:
        need(kind=='native','unknown observation backend');actual=decode(stdout)
    same(actual,expected,'complete '+kind+' observation differs')
    return actual

def c_abi(text):
    found=re.findall(r'\bbool\s+vive_r2_entry\s*\(([^()]*)\)\s*\{',text)
    need(len(found)==1,'unique actual C export required')
    args=found[0].split(',');need(len(args)==3,'actual C arity')
    for n,arg in enumerate(args):
        arg=re.sub(r'\b(?:restrict|__restrict|__restrict__)\b','',arg).strip()
        need(re.fullmatch(r'uint64_t\s+\w+' if n==0 else r'uint64_t\s*\*\s*\w+',arg),'actual C type/order')

def project_import(text,original,target,provider,replacement):
    import os
    lines=text.splitlines(keepends=True);found=[]
    for n,line in enumerate(lines):
        match=re.fullmatch(r'import ([^\s]+\.vive)\n',line)
        if match:
            need((Path(original).parent/match[1]).resolve()==Path(provider),'unexpected import closure')
            found.append(n)
    need(len(found)==1,'expected exactly one provider import')
    n=found[0];old=lines[n]
    new='import '+os.path.relpath(replacement,Path(target).parent)+'\n'
    lines[n]=new;result=''.join(lines)
    restored=result.splitlines(keepends=True);restored[n]=old
    same(''.join(restored),text,'non-import projection changed bytes')
    return result,dict(line=n,before=old,after=new,original=str(original),target=str(target),provider=str(provider),replacement=str(replacement))
