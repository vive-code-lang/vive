#!/usr/bin/env python3
"""Finite checked division replay; original28 math and six host rows stay separate."""
import argparse,difflib,importlib.util,json,os,re,shutil,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[4];CORE=ROOT/'core';HERE=ROOT/'surface/tests/numeric/division';PRIVATE=Path(__file__).parent
INPUT='b75c232b4124f2154a8a94ab89d2e465393ec8cb';COMPAT='482d812ae7f94df4fdbd1981d0cccb747816b4df'
spec=importlib.util.spec_from_file_location('captured_observer',ROOT/'surface/tests/host-fields/captures/indexed/runtime.py');host=importlib.util.module_from_spec(spec);spec.loader.exec_module(host)
host.PRIVATE=PRIVATE  # Identical retained template; portable path only.
require,equal,run_process=host.require,host.equal,host.run_process
ENV={**os.environ,'RUST_MIN_STACK':'16777216','RUSTUP_AUTO_INSTALL':'0'}
SENTINEL=987654321


def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--phase',choices=['baseline','candidate'],required=True);parser.add_argument('--output',type=Path,required=True);parser.add_argument('--lake',type=Path,required=True);parser.add_argument('--numeric-baseline',type=Path,required=True)
 args=parser.parse_args();out=args.output.resolve();out.mkdir(exist_ok=True);lake=args.lake.resolve();report_path=out/(args.phase+'-report.json');require(not report_path.exists(),'preserve previous phase and first failures')
 if args.phase=='candidate':require(json.loads((out/'baseline-report.json').read_text())['status']=='passed','baseline must pass first')
 report={'schema':'division-runtime/1','numeric_baseline':{'directory':str(args.numeric_baseline.resolve()),'source_revision':COMPAT},'phase':args.phase,'status':'running','commands':[],'units':[],'observations':[],
  'counts':{'math_reference':0,'math_native':0,'host_reference':0,'host_safe':0,'host_raw':0,'native_clients':0,'object_compiles':0},
  'limits':['Original28 math rows and six host/capture rows remain separate. No repeated full-word portable multiplication campaign.',
   'Public C pointer ABI and Rust same-entry byvalue ABI observed separately; raw Core numeric JSON is not JS-safe Surface wire.',
   'No performance/size/token/native theorem, new defaults/count/provider limits, or physical load/clear-count claim.']};owned=[]
 def save():report_path.write_text(json.dumps(report,indent=2)+'\n')
 def command(label,argv,cwd=ROOT,stdin=None):
  started=time.monotonic();p=run_process(argv,cwd=cwd,timeout=180,env=ENV,input=stdin) if stdin is not None else run_process(argv,cwd=cwd,timeout=180,env=ENV)
  report['commands'].append({'label':label,'argv':list(map(str,argv)),'cwd':str(cwd),'returncode':p.returncode,'stdout':p.stdout,'stderr':p.stderr,'elapsed':round(time.monotonic()-started,3)});save()
  require(p.returncode==0,label+' failed\n'+p.stderr);return p.stdout
 def frozen(rev,path):return command('freeze-'+path,['git','show',rev+':'+path])
 def reference(identity,source,procedure,rows,inputs):
  tape=[{'id':r['id'],'procedure':procedure,'inputs':values} for r,values in zip(rows,inputs)]
  path=out/(identity+'-reference-inputs.json');path.write_text(json.dumps(tape,indent=2,ensure_ascii=False)+'\n')
  actual=json.loads(command(identity+'-reference',[lake,'env','lean','--run',ROOT/'surface/tests/host-ordering/HostReference.lean',source,path],CORE))
  expected=[{'id':r['id'],'ok':r['expected']['status']=='ok','words':[] if r['expected']['status']=='trap' else[int(r['expected']['value'])],
   'fault':None,'allocations':0,'owners_created':0,'owners_released':[],'elements_held':0,'byte_regions':[]} for r in rows]
  report['units'].append({'id':identity,'reference':{'actual':actual,'expected':expected}});save();equal(actual,expected,identity+' Reference differs')
 def emit(source,entry,style,directory,name):
  target=directory/'generated.vive';command(name+'-emit',[sys.executable,ROOT/'surface/vive','emit-core-export',source,'--entry',entry,'--calls',style,'--export-name',name,'--output',target,'--map',directory/'source-map.json']);return target
 def checked_export(identity,source,procedure,arity,directory):
  command(identity+'-admit',[CORE/'.lake/build/bin/vive','check',source]);snapshot=json.loads(command(identity+'-declarations',[CORE/'.lake/build/bin/declarations','--snapshot',source]))
  proc=next(p for p in snapshot['interface']['procedures'] if p['name']==procedure)
  equal([{k:f[k] for k in ['ty','entry','ok','err']} for f in proc['formals']],
   [{'ty':{'kind':'word'},'entry':True,'ok':True,'err':True}]*arity+[{'ty':{'kind':'word'},'entry':False,'ok':True,'err':False}],'actual public word masks differ')
  symbol='vive_'+identity
  c=command(identity+'-export',[CORE/'.lake/build/bin/nativeC','export',source,procedure,symbol]);path=directory/'unit.c';path.write_text(c)
  match=re.search(r'\bbool\s+'+re.escape(symbol)+r'\s*\(([^)]*)\)',c);require(match is not None,'public C export missing')
  formals=[f.strip() for f in match[1].split(',')];require(len(formals)==arity+1,'public C argument count changed')
  require(all('uint64_t' in f and '*' not in f for f in formals[:-1]),'public C word inputs changed')
  require('uint64_t' in formals[-1] and '*' in formals[-1],'public C pointer output changed')
  report.setdefault('word_api_reviews',[]).append({'unit':identity,'declaration':proc,'actual_c_formals':formals});save();return path
 try:
  report['head_start']=command('head-start',['git','rev-parse','HEAD']).strip();shutil.copyfile(PRIVATE/'runtime.py',out/('producer-'+args.phase+'-runtime.py'));shutil.copyfile(PRIVATE/'observer.rs.in',out/('producer-'+args.phase+'-observer.rs.in'))
  report['tools']={name:command('version-'+name,argv,CORE if name=='lean' else ROOT) for name,argv in [('lean',[lake,'env','lean','--version']),('clang',[shutil.which('clang'),'--version']),('rustc',[shutil.which('rustc'),'-vV'])]}
  cases=json.loads(frozen(INPUT,'surface/tests/numeric/division/CASES.json'))
  require(len(cases['behaviors'])==28 and len(cases['host_composition']['rows'])==6,'frozen row counts')
  layout=out/'frozen';folder=layout/'surface/tests/numeric/division';folder.mkdir(parents=True,exist_ok=True)
  sources=[(INPUT,'surface/tests/numeric/division/'+name) for name in ['candidate.vive','direct-core.vive','host.vive','host-core.vive']]
  sources.append((COMPAT,'surface/tests/numeric/full-word/narrow-control.vive'))
  provider=cases['host_composition']['provider'];sources.extend([(provider['revision'],provider['path']),('062c7bfb846537c8f4d7c13666584d65e45c7fb6','core/bench/defradb-ordering/host.vive')])
  for rev,name in sources:
   path=layout/name;text=frozen(rev,name);path.parent.mkdir(parents=True,exist_ok=True)
   if path.exists():equal(path.read_text(),text,'frozen Source changed')
   else:path.write_text(text)
  specs=[]
  if args.phase=='baseline':
   for entry,names in cases['entries'].items():specs.append(('core_'+entry,folder/'direct-core.vive','core_'+entry,len(names),[r for r in cases['behaviors'] if r['entry']==entry],'math'))
  # Reuse prior full-word qualification's narrow +,-,* byte receipts, no new rows.
  for style in ['inline','shared']:
   for entry in ['add','product','difference']:
    identity='narrow_'+style+'_'+entry;directory=out/(args.phase+'-'+identity);directory.mkdir()
    old_source=layout/'surface/tests/numeric/full-word/narrow-control.vive'
    core=emit(old_source,entry,style,directory,identity)
    api=command(identity+'-api',[sys.executable,ROOT/'surface/vive','api',old_source,'--entry',entry]);(directory/'api.json').write_text(api)
    previous=args.numeric_baseline.resolve()/('baseline-'+identity)
    require(core.read_bytes()==(previous/'generated.vive').read_bytes(),'prior full-word narrow Core bytes changed')
    equal(api,(previous/'api.json').read_text(),'prior full-word small API bytes changed')
    if args.phase=='candidate':
     before=out/('baseline-'+identity);require(core.read_bytes()==(before/'generated.vive').read_bytes(),'division narrow Core bytes changed');equal(api,(before/'api.json').read_text(),'division small API bytes changed')
  if args.phase=='candidate':
   equal(json.loads(command('quotient-api',[sys.executable,ROOT/'surface/vive','api',folder/'candidate.vive','--entry','quotient'])),cases['api_quotient_literal'],'exact quotient API/fingerprint differs')
   for style in ['inline','shared']:
    for entry,names in cases['entries'].items():
     identity='division_'+style+'_'+entry;directory=out/identity;directory.mkdir();core=emit(folder/'candidate.vive',entry,style,directory,identity)
     specs.append((identity,core,identity,len(names),[r for r in cases['behaviors'] if r['entry']==entry],'math'))
  units=[]
  for identity,source,procedure,arity,rows,cohort in specs:
   directory=out/('unit-'+identity);directory.mkdir()
   c=checked_export(identity,source,procedure,arity,directory)
   reference(identity,source,procedure,rows,[[{'kind':'word','value':int(n)} for n in row['inputs']] for row in rows]);report['counts'][cohort+'_reference']+=len(rows)
   units.append({'id':identity,'c':c,'arity':arity,'rows':rows,'cohort':cohort})
  driver=out/(args.phase+'-observer.c');prototypes=[];calls=[];expected=[]
  for unit in units:
   prototypes.append('extern bool vive_'+unit['id']+'('+','.join(['uint64_t']*unit['arity']+['uint64_t*'])+');')
   for row in unit['rows']:
    arguments=','.join(['UINT64_C('+str(int(n))+')' for n in row['inputs']]+['&output'])
    calls.append('{uint64_t output=UINT64_C('+str(SENTINEL)+');bool ok=vive_'+unit['id']+'('+arguments+');printf("{\\"unit\\":\\"'+unit['id']+'\\",\\"id\\":\\"'+row['id']+'\\",\\"ok\\":%s,\\"value\\":",ok?"true":"false");if(ok)printf("%" PRIu64,output);else printf("null");printf(",\\"physical_output\\":%" PRIu64 "}\\n",output);}')
    ok=row['expected']['status']=='ok';value=int(row['expected']['value']) if ok else None
    expected.append({'unit':unit['id'],'id':row['id'],'ok':ok,'value':value,'physical_output':value if ok else SENTINEL})
  driver.write_text('#include <stdint.h>\n#include <stdbool.h>\n#include <inttypes.h>\n#include <stdio.h>\n'+'\n'.join(prototypes)+'\nint main(void){\n'+'\n'.join(calls)+'\nreturn 0;}\n')
  for mode in ['0','3']:
   objects=[]
   for unit in units:
    obj=out/(args.phase+'-O'+mode+'-'+unit['id']+'.o');owned.append(obj);objects.append(obj)
    command(unit['id']+'-O'+mode+'-clang',[shutil.which('clang'),'-std=c11','-O'+mode,'-fexceptions','-fPIC','-I',CORE/'runtime','-c',unit['c'],'-o',obj]);report['counts']['object_compiles']+=1
   binary=out/(args.phase+'-O'+mode+'.bin');owned.append(binary)
   command('O'+mode+'-link',[shutil.which('clang'),'-std=c11','-O'+mode,driver,*objects,'-o',binary]);report['counts']['native_clients']+=1
   actual=[json.loads(line) for line in command('O'+mode+'-run',[binary]).splitlines()]
   report['observations'].append({'cohort':'pure','mode':'O'+mode,'actual':actual,'expected':expected});save();equal(actual,expected,'public C values/activity differ')
   for unit in units:report['counts']['math_native']+=len(unit['rows'])
  # Existing original Store callbacks exercise inline operator operand order/once.
  provider_path=layout/provider['path'];command('host-provider-check',[CORE/'.lake/build/bin/vive','check',provider_path])
  snapshot=json.loads(command('host-provider-snapshot',[CORE/'.lake/build/bin/declarations','--snapshot',provider_path]))
  schemas={n['name']:{'name':n['name'],'fields':[{'name':f['name'],'type':f['ty']} for f in n['fields']],'hostView':True} for n in snapshot['interface']['nominals'] if n.get('hostView') is True}
  for style in (['authored'] if args.phase=='baseline' else ['inline','shared']):
   for entry,shape in cases['host_composition']['entries'].items():
    identity='host_'+style+'_'+entry;directory=out/identity;directory.mkdir();procedure='core_'+entry;source=folder/'host-core.vive'
    rows=[{**r,'inputs':[int(n) for n in r['inputs']]} for r in cases['host_composition']['rows'] if r['entry']==entry]
    if args.phase=='candidate':
     procedure='surface_export';source=directory/'generated.vive';options=['--core-library',provider_path,'--core-query','compiled','--lake',lake]
     api=json.loads(command(identity+'-api',[sys.executable,ROOT/'surface/vive','api',folder/'host.vive','--entry',entry,*options]))
     expected_api={'profile':'scalar-0-readonly-host','module':'division_host','domains':{'Word':[0,'18446744073709551615']},'hosts':[schemas[n] for n in ['Store','Row','Twin']],
      'functions':{entry:{'parameters':[['store',{'host':'Store'}],['n','Word']],'result':shape['result'],'access':{'store':'view'}}}}
     if entry=='selected':expected_api['domains']['Positive']=[2,'18446744073709551615']
     import hashlib
     expected_api['fingerprint']=hashlib.sha256(json.dumps(expected_api,sort_keys=True,separators=(',',':')).encode()).hexdigest();equal(api,expected_api,'host public API differs')
     command(identity+'-emit',[sys.executable,ROOT/'surface/vive','emit-core-export',folder/'host.vive','--entry',entry,'--calls',style,'--output',source,'--map',directory/'source-map.json',*options])
    command(identity+'-admit',[CORE/'.lake/build/bin/vive','check',source])
    reference(identity,source,procedure,rows,[[host.host_input('Store',r['host'],schemas),{'kind':'word','value':r['inputs'][0]}] for r in rows]);report['counts']['host_reference']+=len(rows)
    symbol='vive_division_host';command(identity+'-bind-rust',[CORE/'.lake/build/bin/nativeC','bind-rust',source,directory,procedure,symbol])
    original=(directory/(symbol+'.rs')).read_text();observed,observer=host.observer(original,rows,entry)
    (directory/'generated-original.rs').write_text(original);(directory/'generated-observed.rs').write_text(observed);(directory/'observer.rs').write_text(observer)
    (directory/'observer-companion.diff').write_text(''.join(difflib.unified_diff(original.splitlines(True),observed.splitlines(True),fromfile='generated-original.rs',tofile='generated-observed.rs')))
    for mode in ['0','3']:
     obj=directory/('O'+mode+'.o');binary=directory/('O'+mode+'.bin');owned.extend([obj,binary])
     command(identity+'-O'+mode+'-clang',[shutil.which('clang'),'-std=c11','-O'+mode,'-fexceptions','-fPIC','-I',CORE/'runtime','-c',directory/(symbol+'.c'),'-o',obj]);report['counts']['object_compiles']+=1
     command(identity+'-O'+mode+'-rustc',[shutil.which('rustc'),'--edition=2021','-C','opt-level='+mode,'-Dwarnings',directory/'observer.rs','-C','link-arg='+str(obj),'-o',binary]);report['counts']['native_clients']+=1
     for i,row in enumerate(rows):
      actual=json.loads(command(identity+'-O'+mode+'-'+row['id'],[binary,str(i)]));ok=row['expected']['status']=='ok';value=int(row['expected']['value']) if ok else None
      expected={'safe':{'ok':ok,'value':value},'raw':{'ok':ok,'word':value if ok else 0},'safe_trace':row['expected_trace'],'raw_trace':row['expected_trace'],'unchanged_projected_input':True}
      report['observations'].append({'cohort':'host','unit':identity,'mode':'O'+mode,'id':row['id'],'actual':actual,'expected':expected});save();equal(actual,expected,'inline host operand order/once/result activity differs')
      report['counts']['host_safe']+=1;report['counts']['host_raw']+=1
  report['head_end']=command('head-end',['git','rev-parse','HEAD']).strip();equal(report['head_end'],report['head_start'],'guarded HEAD changed');report['status']='passed'
 except BaseException as error:report['status']='failed';report['error']=str(error);save();raise
 finally:
  processes=run_process(['ps','-eo','pid,args'],timeout=10).stdout
  busy=[line for line in processes.splitlines() if any(str(p) in line for p in owned) and ('rustc ' in line or 'clang ' in line or any(line.split(None,1)[-1].startswith(str(p)) for p in owned))]
  report['cleanup']={'active_owned_consumers':busy,'removed':[],'summed_file_lengths':0}
  if not busy:
   for path in owned:
    if path.is_file():size=path.stat().st_size;report['cleanup']['removed'].append({'path':str(path),'bytes':size});report['cleanup']['summed_file_lengths']+=size;path.unlink()
  save()
 print(json.dumps({'status':report['status'],'counts':report['counts'],'cleanup':report['cleanup']['summed_file_lengths'],'report':str(report_path)}),flush=True)


if __name__=='__main__':main()
