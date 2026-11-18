"""Focused ordered compound joins and physical lifecycle over three ordinary duty stacks."""
import argparse,hashlib,importlib.util,json,os,re,signal,subprocess,sys,time
from collections import Counter
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for name in ['root','output','lake','cc']:p.add_argument('--'+name,type=Path,required=True)
for name in ['revision','tools-source','implementation-revision']:p.add_argument('--'+name,required=True)
p.add_argument('--execute',action='store_true');a=p.parse_args();ROOT=a.root.resolve();out=a.output.resolve();sys.dont_write_bytecode=True;started_at=time.monotonic();PACKET='730801310fe22c9b9d539323b0d5b79f4f2e0966'
def load(name,path):
 spec=importlib.util.spec_from_file_location(name,path);module=importlib.util.module_from_spec(spec);sys.modules[name]=module;spec.loader.exec_module(module);return module
stack=load('_record_site_baseline_stack',ROOT/'surface/tests/resources/stack-four/check.py');model=load('_record_site_baseline_model',ROOT/'surface/tests/resources/stack-four/model.py');require=stack.require
exact=lambda a,b:json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False)
require(a.output.is_absolute() and out!=Path('/tmp') and out.is_relative_to('/tmp'),'fresh absolute /tmp child required');out.mkdir(parents=True,exist_ok=False)
r=dict(status='preparing',revision=a.revision,tools_source_declared=a.tools_source,packet_revision=PACKET,contract_revision=PACKET,commands=[],apis={},reference=[],native=[],source_maps=[],retired=[],provider_contracts={});owned=[];code=1
save=lambda:(out/'report.json').write_text(json.dumps(r,indent=2)+'\n')
def git(*argv):return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()
try:
 require(all(re.fullmatch('[0-9a-f]{40}',pin) for pin in [a.revision,a.tools_source,a.implementation_revision]) and git('rev-parse','HEAD')==a.revision and git('rev-parse',a.tools_source)==a.tools_source and all(v.is_absolute() and v.is_file() for v in [a.lake,a.cc]) and not a.cc.resolve().is_relative_to(ROOT),'full stable source/tool pins and prebuilt Lake required')
 here=ROOT/'surface/tests/resources/ordered-compound-sites';frozen=git('ls-tree','-r','--name-only',PACKET,'--',str(here.relative_to(ROOT))).splitlines();require(len(frozen)==14 and all((ROOT/path).read_bytes()==subprocess.check_output(['git','show',PACKET+':'+path],cwd=ROOT) for path in frozen),'exact original committed fourteen-file packet required')
 contracts_files=[here/'ORIGINS.json',here/'SOURCE-MAPS.json']
 require(all(path.read_bytes()==subprocess.check_output(['git','show',PACKET+':'+str(path.relative_to(ROOT))],cwd=ROOT) for path in contracts_files),'independent additive contracts differ')
 sites=json.loads((here/'SOURCE-MAPS.json').read_text())['sites'];cases=json.loads((here/'CASES.json').read_text());origins=json.loads((here/'ORIGINS.json').read_text());observer=json.loads((here/'OBSERVER.json').read_text());require(cases['schema']=='proposed-multi-ordinary-duty-compound-match-1' and len(cases['rows'])==12 and set(cases['actors'])=={'record','result','named'} and all(info['entry']=='run' for info in cases['actors'].values()),'exact three actors/twelve contexts required')
 for site in sites:
  authored=(here/site['file']).read_text().splitlines()[site['line']-1];require(authored[site['column']-1:]==site['authored'],'manual Source origin literal/column differs')
 provider=ROOT/cases['provider'];require(provider==ROOT/'surface/tests/resources/stack-four/library.vive' and observer['pure_model']=='surface/tests/resources/stack-four/model.py','existing provider/model only')
 controls={json.dumps(row['provider'],sort_keys=True):row['provider'] for row in cases['rows']};require(len(controls)==1 and all(len(model.native_args(row['provider']))==28 for row in cases['rows']),'one input-only finite provider model required')
 pure=out/'model.vive';pure.write_text(model.core(next(iter(controls.values()))))
 selected=[ROOT/path for path in frozen]+contracts_files+[ROOT/path for path in origins['references']]+[ROOT/'surface/tests/resources/stack-four/check.py',ROOT/'surface/tests/resources/stack-four/model.py',ROOT/'surface/tools/provider_snapshot.py',ROOT/'surface/vive',stack.REFERENCE,ROOT/'core/lean-toolchain'];roots,modules,sdk=stack.lean_project_closure();deps=stack.lean_native_dependencies(modules);selected += [v['source'] for v in modules.values()]+[v for v in deps if '.lake' not in v.parts];selected=list(dict.fromkeys(selected));blobs={}
 for path in selected:
  rel=str(path.relative_to(ROOT));require(path.read_bytes()==subprocess.check_output(['git','show',a.revision+':'+rel],cwd=ROOT),'tracked input changed: '+rel);blobs[rel]=git('rev-parse',a.revision+':'+rel)
 transitions={}
 require(origins['implementation_transition_paths']==['core/Vive/Surface/Ownership/Check.lean'] and len(origins['references'])==19,'only reviewed Check transition and18unchanged origins allowed')
 for path in origins['implementation_transition_paths']:
  before=origins['references'][path];after=subprocess.check_output(['git','show',a.implementation_revision+':'+path],cwd=ROOT);blob=git('rev-parse',a.implementation_revision+':'+path);transitions[path]=dict(before=before,implementation_revision=a.implementation_revision,git_blob=blob,sha256=hashlib.sha256(after).hexdigest())
 for path,old in origins['references'].items():
  wanted=transitions.get(path,old);require(hashlib.sha256((ROOT/path).read_bytes()).hexdigest()==wanted['sha256'] and blobs[path]==wanted['git_blob'],'unchanged origin/explicit Check-only transition: '+path)
 tools={name:ROOT/'core/.lake/build/bin'/name for name in ['vive','surfaceCompiler','declarations','nativeC']};tools.update(lake=a.lake,lean=a.lake.parent/'lean',python=Path(sys.executable).resolve(),cc=a.cc);watched=list(dict.fromkeys([*selected,*tools.values(),*[v['artifact'] for v in modules.values()],*[v for v in deps if '.lake' in v.parts],pure,Path(__file__).resolve()]));identities={str(v):stack.guarded_identity(v) for v in watched};stats={v:stack.stat_identity(v) for v in watched}
 def guard():
  require(git('rev-parse','HEAD')==a.revision and not git('status','--porcelain','--untracked-files=no','--','core','surface/compiler','surface/tools','surface/vive',*blobs),'HEAD/tracked source changed');require(all(stack.stat_identity(path)==before for path,before in stats.items()),'watched tool/source/artifact changed')
 env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PATH=os.environ.get('PATH','')+os.pathsep+str(a.lake.parent))
 def run(label,argv,expected=0,diagnostic=None):
  guard();argv=list(map(str,argv));started=time.monotonic();row=dict(label=label,argv=argv,expected_exit=expected,expected_diagnostic=diagnostic)
  with subprocess.Popen(argv,cwd=ROOT/'core',env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,start_new_session=True) as child:
   try:stdout,stderr=child.communicate(timeout=180)
   except (subprocess.TimeoutExpired,KeyboardInterrupt) as error:
    try:os.killpg(child.pid,signal.SIGKILL)
    except ProcessLookupError:pass
    stdout,stderr=child.communicate();row['timeout_or_interrupt']=type(error).__name__
   row.update(exit=child.returncode,stdout=stdout,stderr=stderr,seconds=time.monotonic()-started)
  r['commands'].append(row);(out/(label+'.stdout')).write_text(stdout);(out/(label+'.stderr')).write_text(stderr);save();require(row['exit']==expected and not row.get('timeout_or_interrupt') and (diagnostic is None or diagnostic in stdout+'\n'+stderr),label+': unexpected actual exit/diagnostic');guard();return stdout
 def contracts(interface):
  def selected(name):
   matches=[x for x in interface['procedures'] if x['name']==name];require(len(matches)==1,'missing or ambiguous actual provider procedure');return matches[0]['formals']
  def formal(name,ty,entry,ok,err):return dict(name=name,ty=ty,entry=entry,ok=ok,err=err,loanFrom=None)
  owner=dict(kind='nominal',name='Lease',arguments=[]);word=dict(kind='word')
  expected=origins['provider_formals'];literal={name:[formal('owner',owner,False,True,False),formal('data',word,False,True,True)] for name in ['open_a','open_b','open_c','open_d']};literal['finish']=[formal('owner',owner,True,False,False),formal('data',word,False,True,True)];require(exact(expected,literal),'independent complete provider contract changed');actual={name:selected(name) for name in expected};require(exact(actual,expected),'actual producer/finalizer types or both-exit custody masks differ');return actual
 def emit(label,source,library,calls,core_export):
  path=out/(label+'.vive');mapping=path.with_suffix('.map.json');run(label+'-emit',[ROOT/'surface/vive','emit-core-export',source,'--entry','run','--export-name',core_export,'--calls',calls,'--core-library',library,'--core-query','compiled','--lake',a.lake,'--output',path,'--map',mapping]);stats[path]=stack.stat_identity(path);stats[mapping]=stack.stat_identity(mapping);m=json.loads(mapping.read_text());require(m['source']==source.name and m['mappings'],'actual source map absent or source differs')
  for site in sites:
   if site['file']==source.name:require(any(item.get('source',m['source'])==source.name and item['line']==site['line'] for item in m['mappings']),'selected authored ordered compound site origin absent')
  require(all(0<item['core_line']<=len(path.read_text().splitlines()) and item['column']>0 for item in m['mappings']),'invalid actual map positions')
  r['source_maps'].append(dict(label=label,path=str(mapping),observed=m));save();run(label+'-Core',[tools['vive'],'check',path]);return path
 plan=dict(revision=a.revision,tools_source_declared=a.tools_source,packet_revision=PACKET,contract_revision=PACKET,input_blobs=blobs,inputs=identities,cases=cases,selected_apis=cases['api_literals'],provider_binding_basis=origins['binding_basis'],source_transitions=transitions,counts=dict(commands=208,expected_exit0=208,Reference=48,native=96,maps=24,ELFs=24,contextual_histories=12),limits=['Three bounded shape/depth actors repeat twelve histories across treatments/modes:48Reference/96native are repeated observations. Internal join vectors remain manual; scalar wrappers do not expose inactive lanes or padding.','Pure Core model observes values/custody; only exact physical callbacks establish close count/order/liveness. Native compares the full frozen lifecycle tuple and raw sentinels.','Actual checked provider/model snapshots verify Lease identities and all four open/finish entry/ok/err masks. Source nominal binding follows ordinary compiler admission; physical carriers do not equate nominal types.','Exact stack-four provider/observer/both headers and28provider-only controls remain unchanged. Two legacy names map to one new scalar symbol, selector3 is transport, not owner count.','Full and lawful newest-first partial cleanup can produce identical final event order. Source/maps and route-specific score establish the lifetime phase; trace alone does not.','Shape/depth record2/Result3/named4 is not the exhaustive shape-by-depth crossproduct. No broader policy/resource profile, native theorem, performance or whole-agent gain.']);(out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n');r.update(status='prepared',input_blobs=blobs,inputs=identities);save()
 if not a.execute:code=0
 else:
  r['status']='running';run('native-provider-Core',[tools['vive'],'check',provider]);native=stack.decode(provider,json.loads(run('native-provider-snapshot',[tools['declarations'],'--snapshot',provider])));r['provider_contracts']['native']=contracts(native.interface)
  run('model-Core',[tools['vive'],'check',pure]);modeled=stack.decode(pure,json.loads(run('model-snapshot',[tools['declarations'],'--snapshot',pure])));r['provider_contracts']['modeled']=contracts(modeled.interface);require(exact(stack.public_shape(native.interface),stack.public_shape(modeled.interface)),'modeled and physical provider declarations differ')
  options=['--entry','run','--core-library',provider,'--core-query','compiled','--lake',a.lake]
  for actor,actor_info in cases['actors'].items():
   require(actor_info['owner_count']=={'record':2,'result':3,'named':4}[actor],'exact ordinary duty depth required')
   actor_rows=[row for row in cases['rows'] if row['actor']==actor];require(len(actor_rows)==4,'four contexts peractor required');api=cases['api_literals'][actor];core_export=observer['actors'][actor]['core_export'];c_symbol=observer['actors'][actor]['c_symbol'];compile_defines=['vive_stack408_run3='+c_symbol,'vive_stack408_run4='+c_symbol]
   for treatment in ['control','candidate']:
    source=here/actor_info[treatment]
    checked=json.loads(run(actor+'-'+treatment+'-Source',[ROOT/'surface/vive','check',source,*options]));require(checked['status']=='checked','Source not admitted');observed=json.loads(run(actor+'-'+treatment+'-API',[ROOT/'surface/vive','api',source,*options]));wanted=dict(api,fingerprint=hashlib.sha256(json.dumps(api,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest());require(exact(observed,wanted),'exact selected API differs');r['apis'][actor+'-'+treatment]=observed
    for calls in ['inline','shared']:
     label=actor+'-'+treatment+'-'+calls;core=emit(label+'-native',source,provider,calls,core_export);reference_core=emit(label+'-reference',source,pure,calls,core_export)
     actuals=[json.loads(line) for line in run(label+'-Reference',[a.lake,'env','lean','--run',stack.REFERENCE,reference_core,core_export,*[','.join(map(str,row['inputs'])) for row in actor_rows]]).splitlines()];require(len(actuals)==4,'Reference batch incomplete')
     for literal,actual in zip(actor_rows,actuals):r['reference'].append(dict(actor=actor,treatment=treatment,calls=calls,id=literal['id'],observed=actual));save();require(exact(actual,literal['reference']),'whole frozen Reference tuple differs')
     generated=out/(label+'.c');generated.write_text(run(label+'-native-export',[tools['nativeC'],'export',core,core_export,c_symbol,'--trust-foreign-module',provider]));stats[generated]=stack.stat_identity(generated);require(re.search(r'bool\s+'+re.escape(c_symbol)+r'\s*\(\s*(?:uint64_t\s+\w+\s*,\s*){2}uint64_t\s*\*\s*\w+\s*,\s*uint64_t\s*\*\s*\w+\s*\)\s*\{',generated.read_text()),'actual two-input/two-output prototype differs')
     for opt in ['0','2']:
      binary=out/(label+'-O'+opt);owned.append(binary);headers=[ROOT/observer['provider_header'],ROOT/observer['caller_header']];run(label+'-cc-O'+opt,[a.cc,'-std=c11','-O'+opt,'-Werror=incompatible-pointer-types','-Werror=implicit-function-declaration','-I',ROOT/'core/runtime',*['-D'+v for v in compile_defines],*sum((['-include',h] for h in headers),[]),generated,ROOT/observer['observer'],'-o',binary]);stats[binary]=stack.stat_identity(binary)
      for literal in actor_rows:
       actual=json.loads(run(label+'-O'+opt+'-'+literal['id'],[binary,observer['selector'],*literal['inputs'],*model.native_args(literal['provider'])]));r['native'].append(dict(actor=actor,treatment=treatment,calls=calls,opt=opt,id=literal['id'],observed=actual));save();require(exact(actual,literal['native']),'whole actual native words/events/finalizations/live/sentinels differ')
  require(len(r['commands'])==208 and Counter(x['exit'] for x in r['commands'])=={0:208} and (len(r['reference']),len(r['native']),len(r['source_maps']),len(owned))==(48,96,24,24),'incomplete focused lifecycle matrix');guard();r.update(status='passed',head_after=git('rev-parse','HEAD'),counts=plan['counts']);code=0
except (Exception,KeyboardInterrupt) as error:r.update(status='failed',failure=str(error),failure_type=type(error).__name__)
finally:
 if r['status']=='passed':
  try:
   for path in owned:require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(out),'owned ELF boundary');r['retired'].append(dict(path=str(path),**stack.identity(path)));path.unlink()
   r['retired_absent']=all(not path.exists() for path in owned);require(r['retired_absent'],'owned ELF remains')
  except Exception as error:r.update(status='failed',retirement_failure=str(error));code=1
 elif owned:r['retained_outputs']=[str(path) for path in owned if path.exists()]
 r['seconds']=time.monotonic()-started_at;save();(out/'actual.exit').write_text(str(code)+'\n');(out/'summary.json').write_text(json.dumps(dict(status=r['status'],actual_exit=code,revision=a.revision,tools_source_declared=a.tools_source,head_after=r.get('head_after'),seconds=r['seconds'],counts=r.get('counts'),retired_absent=r.get('retired_absent')),indent=2)+'\n')
print(json.dumps({k:r.get(k) for k in ['status','failure','counts']}));raise SystemExit(code)
