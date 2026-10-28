from pathlib import Path
import json,itertools,subprocess,os
w=Path(__file__).resolve().parent;repo=w/'repo';core=repo/'core';d=w/'records/extra-native';d.mkdir(); lake=Path('/tmp/colang-toolchain/lean-4.19.0-linux/bin/lake')
vec=repo/'surface/tests/collections/vector'; prior=w/'records/physical-candidate'; x=w/'records/extra'
env={**os.environ,'PATH':str(lake.parent)+':'+os.environ['PATH'],'LEAN_NUM_THREADS':'1','PYTHONDONTWRITEBYTECODE':'1'}
events=[]
def run(site,tag,argv,tape=None):
 p=subprocess.Popen(list(map(str,argv)),stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,cwd=core,env=env)
 a,b=p.communicate(tape.encode() if tape else None);events.append(dict(pid=p.pid,exit=p.returncode,label=tag,argv=list(map(str,argv))))
 (d/'commands.json').write_text(json.dumps(events,indent=2)+'\n');(site/tag).write_bytes(a);(site/(tag+'.err')).write_bytes(b)
 assert p.returncode==0,(tag,b.decode()[-1800:]);return a
cases=json.loads((vec/'cases.json').read_text())['cases']
nums=[0,5,7,11,23,42,63,64]
second=[]
for a,b,deny in itertools.product(nums,nums,[-1,0,1]):
 expected=[] if max(a,b)>63 else ([1,0] if deny==0 else [0,max(a,b)])
 second.append(dict(inputs=[a,b],deny_allocation=deny,expected=dict(words=expected,status='returned' if expected else 'trap')))
summary={}
for name,caseset,observer in [('application',cases,vec/'observer.c'),('larger_roundtrip',second,prior/'probe-inline/observer.c')]:
 for mode in ('inline','shared'):
  key=name+'-'+mode;site=d/key;site.mkdir();source=x/key/'lowered.vive'
  operands=[','.join(map(str,c['inputs']))+'/'+str(c.get('deny_allocation',-1)) for c in caseset]
  tape=''.join(' '.join(map(str,[*c['inputs'],c.get('deny_allocation',-1)]))+'\n' for c in caseset)
  ref=[json.loads(t) for t in run(site,'reference',[lake,'env','lean','--run',vec/'Reference.lean',source,*operands]).splitlines()]
  assert len(ref)==len(caseset)
  run(site,'unit.c',[core/'.lake/build/bin/nativeC','export',source,'surface_export','vive_vector'])
  (site/'observer.c').write_bytes(observer.read_bytes())
  labels=['gcc','clang-18']+(['sanitized'] if mode=='shared' else [])
  for cc in labels:
   cmd=['clang-18','-resource-dir','/tmp/vive-code-organization-01a17b22-clang18-runtime/resource','-O1','-fsanitize=address,undefined','-fno-omit-frame-pointer'] if cc=='sanitized' else [cc,'-O2']
   exe=site/(cc+'.run');run(site,cc+'.build',[*cmd,'-std=c11','-I',core/'runtime',site/'observer.c','-o',exe]); actual=[json.loads(t) for t in run(site,cc+'.jsonl',[exe],tape).splitlines()]
   assert len(actual)==len(caseset)
   if cc=='sanitized': assert not (site/(cc+'.jsonl.err')).read_bytes()
   for n,r,c in zip(actual,ref,caseset):
    assert all(n[k]==v for k,v in c['expected'].items()),(c,n)
    assert n['words']==r['words'] and n['status']==r['status'] and n['allocation_attempts']==r['allocation_attempts'] and n['live_blocks']==r['elements_held']==0 and r['fault'] is None
    assert n['successful_allocations']==n['released_blocks']
  summary[key]=dict(rows=len(ref),native_profiles=labels,native_calls=len(ref)*len(labels),core_bytes=source.stat().st_size,c_bytes=(site/'unit.c').stat().st_size)
  if name=='application':
   baseline=prior/key
   summary[key]['c_byte_equal_to_direct']=(site/'unit.c').read_bytes()==(baseline/'unit.c').read_bytes()
   summary[key]['native_observations_equal_to_direct']=(site/'gcc.jsonl').read_bytes()==(baseline/'gcc.jsonl').read_bytes()
  (d/'results.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary))
