# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Bounded Core115 saved consistency; only exact pure judge/oracle AST executes."""
import argparse,ast,hashlib,json,math,os,random,re,stat,sys
from pathlib import Path
sys.dont_write_bytecode=True
REV='0bf10544de101bdbca49785ee46b023409fbaae6';CORE='7b5a248c7b34a957d6666bf76b84032aa2b5b155'
BUILD='5b73b20b658e659216572741af50a0319458808c';SCALAR='a9210dc6c66d792fd37882d7b2a7a8472aca3119';INTAKE='0f523455a5bee39368134b7706cc3b033d8bf233'
JUDGE='c6d3ef923f11f6578f1925a285fdab4f623e3d2e';ORACLE='fe14f68d50c7a6f202742d91e1bb1807d8c58242';PLAN='d33373acc10912bc07460f8ee7ca30ea154210f2'
def need(v,m):
 if not v:raise ValueError(m)
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def decode(b):
 def pairs(rows):
  d={}
  for k,v in rows:need(k not in d,'duplicate JSON key');d[k]=v
  return d
 def bad(s):raise ValueError('nonfinite JSON')
 def fraction(s):
  x=float(s);need(math.isfinite(x),'nonfinite JSON');return x
 return json.loads(b,object_pairs_hook=pairs,parse_float=fraction,parse_constant=bad)
def same(a,b,m):
 need(type(a)is type(b),m)
 if isinstance(a,dict):
  need(a.keys()==b.keys(),m)
  for k in a:same(a[k],b[k],m)
 elif isinstance(a,list):
  need(len(a)==len(b),m)
  for x,y in zip(a,b):same(x,y,m)
 else:need(a==b,m)
def file_bytes(p):
 need(p.is_absolute() and p.resolve(strict=True)==p,'canonical selected regular file')
 with os.fdopen(os.open(p,os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW),'rb') as f:
  a=os.fstat(f.fileno());need(stat.S_ISREG(a.st_mode),'regular selected file');b=f.read();z=os.fstat(f.fileno())
 stamp=lambda s:[s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode]
 need(stamp(a)==stamp(z)==stamp(p.lstat()),'selected file changed while read');return b,stat.S_IMODE(a.st_mode)
def inspect(a):
 root=a.artifacts;need(root.is_absolute() and root.resolve(strict=True)==root and root.is_dir(),'canonical selected payload')
 manifest_raw,_=file_bytes(root/'manifest.json');need(blob(manifest_raw)==a.manifest_blob,'external selected manifest')
 manifest=decode(manifest_raw);same(manifest['source_revision'],REV,'manifest producer');index={r['path']:r for r in manifest['files']}
 need(len(index)==len(manifest['files']),'unique manifest members')
 supplied=[a.original_build,a.original_scalar,a.original_intake];need(all(x is None for x in supplied) or all(x is not None for x in supplied),'all3 original roots or none')
 routes=[('build/',a.original_build),('scalar/',a.original_scalar),('intake/run/',a.original_intake)] if supplied[0] else []
 def read(rel):
  need(rel in index and not Path(rel).is_absolute() and '..'not in Path(rel).parts,'selected manifest member')
  p=root/rel
  for prefix,base in routes:
   if rel.startswith(prefix):p=base/rel[len(prefix):];break
  b,mode=file_bytes(p);row=index[rel]
  same([len(b),format(mode,'04o'),hashlib.sha256(b).hexdigest()],[row['bytes'],row['mode'],row['sha256']],'selected member bytes/mode/SHA')
  need(b[:4]!=b'\x7fELF','ELF excluded');return b
 physical=set()
 for p in root.rglob('*'):
  need(not p.is_symlink(),'payload symlink')
  if p.is_file():physical.add(p.relative_to(root).as_posix())
  else:need(p.is_dir(),'payload special node')
 same(physical,set(index)|{'manifest.json'},'complete physical inventory')
 for rel in index:read(rel)
 def pinned(rel,n,h):
  b=read(rel);need(len(b)==n and blob(b)==h,'fixed producing object: '+rel);return decode(b)
 build=pinned('build/build.json',746928,BUILD);scalar=pinned('scalar/report.json',426982,SCALAR);intake=pinned('intake/run/report.json',38307,INTAKE)
 same([build['status'],build['revision'],build['core_tree'],build['exit_code'],build['controller_exit_code'],build['first_failure']],['passed',REV,CORE,0,0,None],'actual build envelope')
 same([intake['status'],intake['source_revision'],intake['build_revision'],intake['Core_tree'],intake['first_failure']],['passed-twelve-actor-Core115-static-intake',REV,REV,CORE,None],'intake envelope')
 same([len(build['tool_artifacts']),len(build['host_build_tools'])],[4,2],'exact4+2 tool facts')
 tools=build['tool_artifacts']+build['host_build_tools'];same(intake['actual_tool_facts_initial'],tools,'initial six facts');same(intake['actual_tool_facts_final'],tools,'final six facts')
 same([Path(r['path']).name for r in tools],['vive','declarations','nativeC','packageCore','lake','lean'],'tool order')
 same(build['command'],[tools[4]['path'],'build','Vive','vive','declarations','nativeC','packageCore'],'actual ordered build command')
 same(len(build['commands']),1,'one build actor');cmd=build['commands'][0]
 same([cmd['argv'],cmd['launched'],cmd['completed'],cmd['returncode'],cmd['outcome']],[build['command'],True,True,0,'completed'],'actual build actor')
 for ch in ('stdout','stderr'):
  raw=read('build/'+ch+'.bin');same([len(raw),blob(raw)],[cmd[ch]['bytes'],cmd[ch]['blob']],'build raw streams')
 same(read('build/stderr.bin'),b'','actual build stderr')
 same(blob(read('build/controller.py')),'440e8d1b8a4e46239d7a0653726ae40fabbf722b','executed recorder source')
 src=read('intake/source/check.py');need(blob(src)==JUDGE,'Root-selected pure judge source')
 t=ast.parse(src);selected=[n for n in t.body if isinstance(n,ast.FunctionDef)and n.name in ('need','same','decode','judge')];need(len(selected)==4,'closed judge projection')
 env=dict(json=json,re=re);exec(compile(ast.Module(body=selected,type_ignores=[]),'<saved-pure-judge>','exec'),env)
 plan=pinned('intake/source/PLAN.json',14589,PLAN);snapshot=pinned('intake/source/READER-SNAPSHOT.json',3658,'743e672b9a2c181a51a32c3cfddaeab353a70bc9');duties=pinned('intake/source/CONDITIONAL-DUTIES.json',700,'8500b2f0a531f2f67e2b70a46d6efa0df12d4a03')
 same(intake['planned'],plan['actors'],'frozen12 inventory');same(len(intake['rows']),12,'complete12 actors');same(intake['environment'],build['environment'],'intake environment')
 logical=Path(tools[0]['path']).parents[4];replace={'$ROOT':str(logical),'$LAKE':tools[4]['path'],'$LEAN':tools[5]['path'],'$VIVE':tools[0]['path'],'$DECLARATIONS':tools[1]['path']}
 def expand(s):return str(logical/s[6:]) if s.startswith('$ROOT/') else replace.get(s,s)
 for row,spec in zip(intake['rows'],plan['actors']):
  for k,v in spec.items():same(row[k],[expand(x)for x in v]if k=='argv'else v,'intake spec association')
  same([row['cwd'],row['timeout'],row['environment'],row['status'],row['launched'],row['validated']],[str(logical/'core'),900,build['environment'],'completed',True,True],'intake execution record')
  streams=[]
  for ch in ('stdout','stderr'):
   raw=read('intake/run/'+spec['label']+'.'+ch);same([len(raw),blob(raw)],[row[ch]['bytes'],row[ch]['blob']],'intake raw streams');streams.append(raw)
  value=env['judge'](spec,row['returncode'],*streams,snapshot,duties);same(row['result'],value,'pure frozen classifier result')
 same([intake['Source'],intake['Reference_native'],intake['Cbuilds'],intake['new_approval']],[0,0,0,None],'intake scope')
 git=decode(read('git-sources.json'));same(git['revision'],REV,'selected Git source revision')
 for r in git['files']:
  same(blob(read(r['stored'])),r['blob'],'selected Git blob bytes')
  need(r['mode']in('100644','100755','120000'),'supported Git modes')
  if r['mode']=='120000':need(r['stored'].endswith('.gitlink'),'link bytes explicitly encoded')
 oracle=read('inputs/surface/tests/oracles.py');need(blob(oracle)==ORACLE,'independent producing oracle')
 tree=ast.parse(oracle);nodes=[]
 for n in tree.body:
  if isinstance(n,ast.FunctionDef)and n.name in ('ok','expected','corpus'):nodes.append(n)
  elif isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in ('TRAP','KNOWN'):nodes.append(n)
 need(len(nodes)==5,'closed4KB oracle projection');o=dict(random=random);exec(compile(ast.Module(body=nodes,type_ignores=[]),'<saved-independent-oracle>','exec'),o)
 for entry,inputs,answer in o['KNOWN']:same(o['expected'](entry,inputs),answer,'independent literal formula anchor')
 cases=sorted(o['corpus'](),key=lambda c:c['id']);same(len(cases),391,'independent corpus391')
 same([scalar['status'],scalar['passed'],scalar['base_commit'],scalar['expected_cases'],scalar['seed'],scalar['native_profiles']],['passed',True,REV,391,7823,['-O0','-O2']],'scalar envelope')
 same(len(scalar['cases']),391,'complete scalar cases')
 for row,expected in zip(scalar['cases'],cases):
  for k,v in expected.items():same(row[k],v,'independent scalar case/input/answer')
  case=row['id'];same([row['generated_core'],row['source_map'],row['status']],[case+'/generated.vive',case+'/source-map.json','passed'],'scalar artifact association')
  same(row['source'],'surface/spec/examples/sum.vive'if row['entry']=='sum_to'else'surface/tests/programs/scalars.vive','scalar source association')
  outcomes={role:expected['expected']for role in('reference','native-O0','native-O2')};same(row['outcomes'],outcomes,'all1173 exact typed scalar results')
  same(env['decode'](read('scalar/witnesses/'+case+'/outcomes.json')),outcomes,'percase retained outcomes')
  need(all('scalar/witnesses/'+case+'/'+name in index for name in('generated.vive','source-map.json','program.c')),'complete percase products')
 for name,value in [('source-edit',4),('cosmetic-edit',10),('domain-guard-mutation',21)]:
  same(env['decode'](read('scalar/witnesses/controls/'+name+'/outcomes.json')),{role:dict(status='ok',value=value)for role in('reference','native-O0','native-O2')},'frozen edit/mutation controls')
 changed=env['decode'](read('scalar/witnesses/controls/comparison-mutation/outcomes.json'))
 same(set(changed),{'reference','native-O0','native-O2'},'comparison control routes')
 for v in changed.values():need(v!=o['expected']('sum_to',[4]),'comparison mutant must differ per original control')
 return dict(status='passed-offline-Core115-saved-consistency',source_revision=REV,manifest_blob=a.manifest_blob,members=len(index)+1,scalar_cases=391,primary_Reference=391,primary_native=782,intake_actors=12,theorem_count=intake['rows'][0]['result']['theorem_count'],actual_target_replays=0,lookup_basis='explicit-original-roots'if routes else'selected-payload',limits='Saved consistency and independent frozen scalar equations, not execution authentication, historical inode reconstruction, new tool approval, stdlib/native theorem or performance/token acceptance.')
def main():
 p=argparse.ArgumentParser();p.add_argument('--artifacts',type=Path,required=True);p.add_argument('--manifest-blob',required=True);p.add_argument('--output',type=Path,required=True)
 for name in ('original-build','original-scalar','original-intake'):p.add_argument('--'+name,type=Path)
 a=p.parse_args();need(not a.output.exists(),'fresh output required')
 def audit(event,args):
  if event in('subprocess.Popen','os.system','os.fork','os.posix_spawn','os.kill','os.killpg','socket.connect')or event.startswith(('os.exec','ctypes.')):raise RuntimeError('offline reader forbids process/signal/network effects')
  if event=='import'and args[0].split('.')[0]in('surface','compiler','subprocess','threading'):raise RuntimeError('offline reader forbids compiler/target imports')
 sys.addaudithook(audit)
 try:r=inspect(a);code=0
 except Exception as e:r=dict(status='refused-offline-Core115',error=type(e).__name__,reason=str(e));code=1
 raw=json.dumps(r,indent=2)+'\n'
 with a.output.open('x')as f:f.write(raw)
 print(raw,end='');return code
if __name__=='__main__':raise SystemExit(main())
