"""Copyable outcome expression joins through the existing producer pointer ABI.
Prepare only by default; Original controls and candidates share the exact frozen expectations.
"""
import argparse,hashlib,importlib.util,json,os,re,signal,subprocess,sys,time
from collections import Counter
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for name in ['root','output','lake','cc']:p.add_argument('--'+name,type=Path,required=True)
for name in ['revision','tools-source','packet-revision']:p.add_argument('--'+name,required=True)
p.add_argument('--execute',action='store_true');a=p.parse_args();ROOT=a.root.resolve();out=a.output.resolve();sys.dont_write_bytecode=True;started_at=time.monotonic()
def load(name,path):
 spec=importlib.util.spec_from_file_location(name,path);module=importlib.util.module_from_spec(spec);sys.modules[name]=module;spec.loader.exec_module(module);return module
stack=load('_outcome_runtime_stack',ROOT/'surface/tests/resources/stack-four/check.py');records=load('_outcome_runtime_records',ROOT/'surface/tests/records/native/check.py');outcomes=load('_outcome_runtime_shapes',ROOT/'surface/tests/records/native-outcomes/check.py');require=stack.require
exact=lambda a,b:json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False)
require(a.output.is_absolute() and out!=Path('/tmp') and out.is_relative_to('/tmp'),'fresh absolute /tmp child required');out.mkdir(parents=True,exist_ok=False)
r=dict(status='preparing',revision=a.revision,tools_source_declared=a.tools_source,packet_revision=a.packet_revision,commands=[],apis={},source_maps=[],reference=[],native=[],pointer_definitions=[],retired=[]);owned=[];code=1
save=lambda:(out/'report.json').write_text(json.dumps(r,indent=2)+'\n')
def git(*argv):return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()
try:
 require(all(re.fullmatch('[0-9a-f]{40}',pin) for pin in [a.revision,a.tools_source,a.packet_revision]) and git('rev-parse','HEAD')==a.revision and git('rev-parse',a.tools_source)==a.tools_source,'full stable source/tool/packet pins required')
 require(sys.platform.startswith('linux') and all(v.is_absolute() and v.is_file() for v in [a.lake,a.cc]) and not a.cc.resolve().is_relative_to(ROOT),'absolute prebuilt Lake/system CC required')
 here=ROOT/'surface/tests/outcome-match-value';names=['ADOPTION.json','CASES.json','DESIGN.md','FENCES.json','ORIGINS.json','SOURCE-MAPS.json','named-control.vive','named-candidate.vive','result-control.vive','result-candidate.vive'];frozen=[str((here/name).relative_to(ROOT)) for name in names];require(all((ROOT/path).read_bytes()==subprocess.check_output(['git','show',a.packet_revision+':'+path],cwd=ROOT) for path in frozen),'original ten-file packet differs')
 for name in ['API-SELECTION.json','API-SELECTION-NOTE.md']:require((here/name).read_bytes()==subprocess.check_output(['git','show','7fc8921551b2c1fddab1a401e98f951fb68b04b7:'+str((here/name).relative_to(ROOT))],cwd=ROOT),'canonical API selection addendum differs')
 selected_apis=json.loads((here/'API-SELECTION.json').read_text())['entries'];cases=json.loads((here/'CASES.json').read_text());origins=json.loads((here/'ORIGINS.json').read_text())['references'];sites=json.loads((here/'SOURCE-MAPS.json').read_text())['sites'];require(cases['schema']=='copyable-outcome-match-manual-1' and set(cases['actors'])=={'named','result'} and len(cases['rows'])==8,'exact two-actor/eight-tuple packet required')
 selected=[here/'API-SELECTION.json',here/'API-SELECTION-NOTE.md',here/'runtime.py',here/'SOURCE-TRANSITIONS.json',ROOT/'core/Vive/Surface/Ownership/Model.lean',*[ROOT/path for path in frozen]]+[ROOT/path for path in origins]+[ROOT/'surface/tests/resources/stack-four/check.py',ROOT/'surface/tests/records/native/check.py',ROOT/'surface/tests/records/native-outcomes/check.py',stack.REFERENCE,ROOT/'surface/vive',ROOT/'surface/tools/provider_snapshot.py',ROOT/'core/lean-toolchain',*sorted((ROOT/'core/runtime').rglob('*.h'))]
 roots,modules,sdk=stack.lean_project_closure();deps=stack.lean_native_dependencies(modules);selected += [v['source'] for v in modules.values()]+[v for v in deps if '.lake' not in v.parts];selected=list(dict.fromkeys(selected));blobs={}
 for path in selected:
  rel=str(path.relative_to(ROOT));require(path.read_bytes()==subprocess.check_output(['git','show',a.revision+':'+rel],cwd=ROOT),'tracked input differs: '+rel);blobs[rel]=git('rev-parse',a.revision+':'+rel)
 transitions=json.loads((here/'SOURCE-TRANSITIONS.json').read_text());reviewed={'core/Vive/Surface/Ownership/Model.lean','core/Vive/Surface/Elaboration/Expressions.lean','core/Vive/Surface/Aggregate.lean','core/Vive/Surface/Body.lean'}
 require(transitions['schema']=='copyable-outcome-match-source-transitions-1' and set(transitions['paths'])==reviewed,'only four reviewed implementation paths may transition')
 for path,item in transitions['paths'].items():
  require(git('rev-parse',transitions['baseline_revision']+':'+path)==item['before']['git_blob'] and hashlib.sha256(subprocess.check_output(['git','show',transitions['baseline_revision']+':'+path],cwd=ROOT)).hexdigest()==item['before']['sha256'],'reviewed before origin differs')
  require(git('rev-parse',item['implementation_revision']+':'+path)==item['git_blob'] and blobs[path]==item['git_blob'] and hashlib.sha256((ROOT/path).read_bytes()).hexdigest()==item['sha256'],'reviewed after implementation differs')
  if path in origins:require(item['before']==origins[path],'frozen reviewed origin differs')
  else:require(path=='core/Vive/Surface/Ownership/Model.lean','unexpected extra transition context')
 for path,old in origins.items():
  expected=transitions['paths'].get(path,old);require(hashlib.sha256((ROOT/path).read_bytes()).hexdigest()==expected['sha256'] and blobs[path]==expected['git_blob'],'unchanged origin/explicit transition: '+path)
 actors={};cells=[];pointer_plan={'produce':dict(inputs=2,outputs=3,output_formals=['v0','v1','v2'])}
 expected_native_words=dict(carrier='word-leaves-v1',parameters=[['gate',0,1],['fail',1,1]],result_words=3,input_formals=['v3','v4'],output_formals=['v0','v1','v2'])
 for actor,meta in cases['actors'].items():
  group=[row for row in cases['rows'] if row['actor']==actor];require(len(group)==4 and sorted(row['inputs'] for row in group)==[[0,0],[0,1],[1,0],[1,1]],'four Gate histories per actor')
  require(meta['scalar_entry']=='run' and meta['raw_entry']=='produce' and cases['api_selection'][actor]['produce']['functions']['produce']['native_words']==expected_native_words,'manual producer ABI requires two inputs and three outputs')
  manual=[dict(id=row['id'],entry='produce',flat_inputs=row['inputs'],expected=dict(pointer_root=row['producer_pointer'])) for row in group]
  for row in group:require(row['producer_pointer']['words']==(row['producer_reference']['words'] if row['producer_reference']['ok'] else [987654321,987654322,987654323]),'manual three-word pointer status/sentinel plan differs')
  for treatment in ['control','candidate']:
   directory=out/actor/treatment;directory.mkdir(parents=True);source=directory/meta[treatment];source.write_bytes((here/meta[treatment]).read_bytes());actors[(actor,treatment)]=dict(source=source,rows=group)
   for calls in ['inline','shared']:
    work=directory/calls;work.mkdir();header=work/'pointer-contract.h';header.write_text(records.pointer_header(pointer_plan));consumer=work/'consumer.c';consumer.write_text(records.consumer(manual,pointer_plan));cells.append(dict(actor=actor,treatment=treatment,calls=calls,work=work,header=header,consumer=consumer))
 tools={name:ROOT/'core/.lake/build/bin'/name for name in ['vive','surfaceCompiler','nativeC']};tools.update(lake=a.lake,lean=a.lake.parent/'lean',cc=a.cc,python=Path(sys.executable).resolve());watched=list(dict.fromkeys([*selected,*tools.values(),*[v['artifact'] for v in modules.values()],*[v for v in deps if '.lake' in v.parts],*[directory['source'] for directory in actors.values()],*[p for c in cells for p in [c['header'],c['consumer']]],Path(__file__).resolve()]));identities={str(v):stack.guarded_identity(v) for v in watched};stats={v:stack.stat_identity(v) for v in watched}
 def register(path):stats[path]=stack.stat_identity(path)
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
  r['commands'].append(row);(out/(label+'.stdout')).write_text(stdout);(out/(label+'.stderr')).write_text(stderr);save();require(row['exit']==expected and not row.get('timeout_or_interrupt') and (diagnostic is None or diagnostic in stdout+'\n'+stderr),label+': unexpected actual status/diagnostic');guard();return stdout
 def emit(actor,treatment,entry,calls,work):
  source=actors[(actor,treatment)]['source'];core=work/(entry+'.vive');mapping=core.with_suffix('.map.json');run(actor+'-'+treatment+'-'+entry+'-'+calls+'-emit',[ROOT/'surface/vive','emit-core-export',source,'--entry',entry,'--export-name','surface_export','--calls',calls,'--output',core,'--map',mapping]);register(core);register(mapping);m=json.loads(mapping.read_text());require(m['source']==source.name and m['mappings'],'actual source map is absent or names another source')
  require(all(0<x['core_line']<=len(core.read_text().splitlines()) and x['column']>0 for x in m['mappings']),'actual map position invalid')
  wanted=[s for s in sites if s['file']==source.name and ((entry=='produce' and 'pub run(' not in s['authored']) or (entry=='run' and 'pub run(' in s['authored']))]
  for site in wanted:require(any(x.get('source',m['source'])==source.name and x['line']==site['line'] for x in m['mappings']),'selected control source origin absent')
  r['source_maps'].append(dict(actor=actor,treatment=treatment,entry=entry,calls=calls,path=str(mapping),expected=wanted,observed=m));save();run(actor+'-'+treatment+'-'+entry+'-'+calls+'-Core',[tools['vive'],'check',core]);return core
 planned=sum(1+2+2*2*2+2*(1+1+2*2) for _ in actors);require(planned==92,'unexpected final command enumeration')
 plan=dict(revision=a.revision,tools_source_declared=a.tools_source,packet_revision=a.packet_revision,input_blobs=blobs,inputs=identities,cases=cases,selected_apis=selected_apis,source_transitions=transitions,counts=dict(commands=92,expected_exit0=92,Reference=32,native_pointer=64,maps=16,ELFs=16,contextual_histories=8),pointer_plan=pointer_plan,lean_project_roots=roots,lean_sdk_boundaries=sdk,limits=['Original statement controls and outcome-expression candidates repeat the same eight manual contexts;32Reference/64native pointer observations are not fresh histories.','The pre-change control baseline established the existing two-input/three-output pointer ABI at its own pin; this is a separate new treatment qualification.','Full pointer outputs observe active/padding words and trap sentinels; scalar run is Source/API/Core only.','Generated value-root false-zero contract remains unrun here. Native pointer observations do not imply that route.','Pure sources use no foreign grant/provider. No broader permission, theorem, performance/size/token or whole-agent claim.']);(out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n');r.update(status='prepared',input_blobs=blobs,inputs=identities);save()
 if not a.execute:code=0
 else:
  r['status']='running'
  for (actor,treatment),data in actors.items():
   source=data['source'];label=actor+'-'+treatment;run(label+'-Source',[ROOT/'surface/vive','check',source]);r['apis'].setdefault(actor,{});r['apis'][actor][treatment]={}
   for entry in ['run','produce']:
    actual=json.loads(run(label+'-'+entry+'-API',[ROOT/'surface/vive','api',source,'--entry',entry]));literal=selected_apis[actor][entry];wanted={**literal,'fingerprint':hashlib.sha256(json.dumps(literal,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()};r['apis'][actor][treatment][entry]=actual;save();require(exact(actual,wanted),'manual selected API differs: '+label+'/'+entry)
   for cell in [x for x in cells if x['actor']==actor and x['treatment']==treatment]:
    calls=cell['calls'];work=cell['work'];emit(actor,treatment,'run',calls,work);core=emit(actor,treatment,'produce',calls,work)
    observed=[json.loads(line) for line in run(label+'-'+calls+'-Reference',[a.lake,'env','lean','--run',stack.REFERENCE,core,'surface_export',*[','.join(map(str,row['inputs'])) for row in data['rows']]]).splitlines()];require(len(observed)==4,'incomplete producer Reference batch')
    for literal,actual in zip(data['rows'],observed):r['reference'].append(dict(actor=actor,treatment=treatment,calls=calls,id=literal['id'],observed=actual));require(exact(actual,literal['producer_reference']),'whole producer Reference tuple differs')
    generated=work/'produce.c';generated.write_text(run(label+'-'+calls+'-pointer-export',[tools['nativeC'],'export',core,'surface_export','vive_r411_produce']));register(generated);definition=outcomes.pointer_prototype(generated,'vive_r411_produce',pointer_plan['produce']);r['pointer_definitions'].append(dict(actor=actor,treatment=treatment,calls=calls,path=str(generated),definition=definition));save()
    for opt in ['0','2']:
     binary=work/('pointer-O'+opt);owned.append(binary);run(label+'-'+calls+'-cc-O'+opt,[a.cc,'-std=c11','-O'+opt,'-Werror=incompatible-pointer-types','-Werror=implicit-function-declaration','-I',ROOT/'core/runtime','-include',cell['header'],generated,cell['consumer'],'-o',binary]);register(binary);actuals=[json.loads(line) for line in run(label+'-'+calls+'-pointer-O'+opt,[binary]).splitlines()];require(len(actuals)==4,'pointer observer omitted a context')
     for literal,actual in zip(data['rows'],actuals):r['native'].append(dict(actor=actor,treatment=treatment,calls=calls,opt=opt,id=literal['id'],observed=actual));save();require(exact(actual,dict(id=literal['id'],**literal['producer_pointer'])),'full pointer status/three output words differ')
  require(len(r['commands'])==92 and Counter(x['exit'] for x in r['commands'])=={0:92} and (len(r['reference']),len(r['native']),len(r['source_maps']),len(r['pointer_definitions']),len(owned))==(32,64,16,8,16),'incomplete actual final matrix');guard();r.update(status='passed',head_after=git('rev-parse','HEAD'),counts=plan['counts']);code=0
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
