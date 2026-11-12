#!/usr/bin/env python3
"""Bounded nested-host replay using existing one-hop process/ABI helpers."""
import argparse,difflib,hashlib,importlib.util,json,re,shutil,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[4]
spec=importlib.util.spec_from_file_location('host_runtime',ROOT/'surface/tests/host-fields/runtime.py')
common=importlib.util.module_from_spec(spec);spec.loader.exec_module(common)
require,equal,run_process=common.require,common.equal,common.run_process
CORE=ROOT/'core';HERE=ROOT/'surface/tests/host-fields/paths';PRIVATE=Path(__file__).parent
FREEZE='c5b9833f2';SYMBOL='vive_nested_host_worker'


def host_input(name,data,schemas):
 fields=[]
 for field in schemas[name]['fields']:
  value=data[field['name']];kind=field['type']['kind']
  if kind=='host-record':fields.append(host_input(field['type']['name'],value,schemas))
  else:fields.append({'kind':'word' if kind=='word' else 'boolean','value':value})
 return {'kind':'record','name':name,'fields':fields}


def observer(original,rows,entry):
 signature=next(line for line in original.splitlines() if line.startswith('pub fn evaluate<'))
 raw_signature=signature.replace('evaluate<','observe_raw<').replace('-> Option<u64>','-> (bool,u64)')
 require('fn entry(api: *const HostApi, x0: *const u8, x1: u64) -> Output;' in original,'public marshal signature changed')
 require('f2: u64,' in original,'public carrier changed')
 require('let out = unsafe { entry(host_api::<H>(), x0 as *const _ as *const u8, x1) };' in original,'safe marshal changed')
 companion='\n// Observer-only same public entry/host_api, actual inactive carrier inspection.\n'+raw_signature+'\n    let out=unsafe{entry(host_api::<H>(),x0 as *const _ as *const u8,x1)};\n    (out.ok,out.f2)\n}\n'
 tail='}\npub use self::binding::evaluate;';require(original.count(tail)==1,'binding module boundary changed')
 observed=original.replace(tail,companion+'}\npub use self::binding::{evaluate,observe_raw};')
 literals=[]
 for row in rows:
  host=row['host'].get('root',row['host']);a=host['primary'];b=host['mirror'];dynamic='value_sequence' in a;seq=a.get('value_sequence',[a.get('value',0)]*2)
  literals.append('Case{a:'+str(a.get('value',0))+'u64,ar:'+str(a['ready']).lower()+',b:'+str(b['value'])+'u64,br:'+str(b['ready']).lower()+',gate:'+str(row['inputs'][0])+'u64,dynamic:'+str(dynamic).lower()+',sequence:['+','.join(str(v)+'u64' for v in seq)+']},')
 envelope='type Envelope=Envelope;\n fn envelope_root<\'call>(x:&\'call Envelope)->&\'call Root{x.trace.record(7,0);&x.root}' if 'type Envelope;' in original else ''
 rust=(PRIVATE/'observer.rs.in').read_text().replace('@ENVELOPE@',envelope).replace('@ARG@','&outer' if entry=='deep' else '&outer.root').replace('@CASES@','\n'.join(literals))
 return observed,rust


def main():
 parser=argparse.ArgumentParser()
 parser.add_argument('--phase',choices=['baseline','candidate'],required=True)
 parser.add_argument('--output',type=Path,required=True)
 parser.add_argument('--lake',type=Path,required=True)
 args=parser.parse_args();OUT=args.output.resolve();LAKE=args.lake.resolve()
 OUT.mkdir(exist_ok=True);report_path=OUT/(args.phase+'-report.json');require(not report_path.exists(),'preserve prior report/failure; reviewed resume required')
 if args.phase=='candidate':require(json.loads((OUT/'baseline-report.json').read_text())['status']=='passed','baseline not passed')
 cases=json.loads((HERE/'CASES.json').read_text());schemas={row['name']:row for row in cases['host_schema']}
 report={'schema':'nested-host-runtime/1','phase':args.phase,'freeze':FREEZE,'status':'running','commands':[],'units':[],'observations':[],
  'counts':{'reference':0,'native_static_safe':0,'native_static_raw':0,'native_dynamic_safe':0,'native_dynamic_raw':0,'builds':0},
  'limits':['By-value public ABI; inactive false word0 is not Source payload; original reused sentinel forecasts retained/inapplicable.',
   'Fourteen reused static plus four manual rows; two reused dynamic leaf cases have newly authored complete prefix callback traces.',
   'Safe/raw reset private callback state; no physical load-count, generic lifetime, speed/size/token theorem.']}
 owned=[]
 def save():report_path.write_text(json.dumps(report,indent=2)+'\n')
 def command(label,argv,cwd=ROOT):
  started=time.monotonic();p=run_process(argv,cwd=cwd,timeout=120)
  report['commands'].append({'label':label,'argv':list(map(str,argv)),'cwd':str(cwd),'returncode':p.returncode,'stdout':p.stdout,'stderr':p.stderr,'elapsed':round(time.monotonic()-started,3)});save()
  require(p.returncode==0,label+' failed\n'+p.stderr);return p.stdout
 try:
  report['head_start']=command('head-start',['git','rev-parse','HEAD']).strip()
  report['tools']={name:command('version-'+name,argv,CORE if name=='lean' else ROOT) for name,argv in [('lean',[LAKE,'env','lean','--version']),('rustc',[shutil.which('rustc'),'-vV']),('clang',[shutil.which('clang'),'--version'])]}
  equal(cases,json.loads(command('freeze-cases',['git','show',FREEZE+':surface/tests/host-fields/paths/CASES.json'])),'frozen CASES changed')
  for file in ['runtime.py','observer.rs.in']:shutil.copyfile(PRIVATE/file,OUT/('producer-'+args.phase+'-'+file))
  frozen=OUT/'frozen';frozen.mkdir(exist_ok=True)
  for name in ['provider.vive','direct-core.vive','accessor.vive','candidate.vive']:
   text=command('freeze-'+name,['git','show',FREEZE+':surface/tests/host-fields/paths/'+name]);path=frozen/name
   if path.exists():equal(path.read_text(),text,'frozen input changed')
   else:path.write_text(text)
  provider=frozen/'provider.vive';command('provider-admit',[CORE/'.lake/build/bin/vive','check',provider])
  report['provider_snapshot']=json.loads(command('provider-snapshot',[CORE/'.lake/build/bin/declarations','--snapshot',provider]))
  unit_specs=[]
  if args.phase=='baseline':
   unit_specs.extend([('direct-core','authored',entry) for entry in cases['entries']]);kind='accessor'
  else:kind='candidate'
  unit_specs.extend([(kind,style,entry) for style in ['inline','shared'] for entry in cases['entries']])
  for kind,style,entry in unit_specs:
   identity='-'.join([kind,style,entry]);directory=OUT/identity;require(not directory.exists(),'preserve previous unit '+identity);directory.mkdir()
   shape=cases['entries'][entry];procedure=shape['core'] if kind=='direct-core' else 'surface_export'
   if kind=='direct-core':source=frozen/'direct-core.vive'
   else:
    source=directory/'generated.vive';options=['--core-library',provider,'--core-query','compiled','--lake',LAKE]
    command(identity+'-check',[sys.executable,ROOT/'surface/vive','check',frozen/(kind+'.vive'),*options])
    api=json.loads(command(identity+'-api',[sys.executable,ROOT/'surface/vive','api',frozen/(kind+'.vive'),'--entry',entry,*options]))
    roots=['Root','Child','Twin']+(['Envelope'] if entry=='deep' else [])
    expected={'profile':'scalar-0-readonly-host','module':'nested_host_accessors' if kind=='accessor' else 'nested_host_fields','domains':{'Wide':[0,63]},'hosts':[r for r in cases['host_schema'] if r['name'] in roots],
     'functions':{entry:{'parameters':[['outer' if entry=='deep' else 'row',{'host':shape['root']}],['gate','Bool']],'result':'Wide','access':{'outer' if entry=='deep' else 'row':'view'}}}}
    expected['fingerprint']=hashlib.sha256(json.dumps(expected,sort_keys=True,separators=(',',':')).encode()).hexdigest();equal(api,expected,'selected API differs')
    command(identity+'-emit',[sys.executable,ROOT/'surface/vive','emit-core-export',frozen/(kind+'.vive'),'--entry',entry,'--calls',style,'--export-name','surface_export','--output',source,'--map',directory/'source-map.json',*options])
   command(identity+'-admit',[CORE/'.lake/build/bin/vive','check',source]);unit={'id':identity,'source':str(source)};report['units'].append(unit)
   static=[r for r in cases['behaviors'] if r['entry']==entry];dynamic=cases['native_only_effect_controls'] if entry=='repeated' else [];rows=static+dynamic
   tape=[{'id':r['id'],'procedure':procedure,'inputs':[host_input(shape['root'],r['host'],schemas),{'kind':'word','value':r['inputs'][0]}]} for r in static]
   tape_path=directory/'reference-inputs.json';tape_path.write_text(json.dumps(tape,indent=2)+'\n')
   actual=json.loads(command(identity+'-reference',[LAKE,'env','lean','--run',ROOT/'surface/tests/host-ordering/HostReference.lean',source,tape_path],CORE))
   expected=[{'id':r['id'],'ok':r['expected']['status']=='returned','words':r['expected_reference']['outputs'],'fault':None,'allocations':0,'owners_created':0,'owners_released':[],'elements_held':0,'byte_regions':[]} for r in static]
   unit['reference']={'actual':actual,'expected':expected};save();equal(actual,expected,identity+' Reference differs');report['counts']['reference']+=len(static)
   command(identity+'-bind-rust',[CORE/'.lake/build/bin/nativeC','bind-rust',source,directory,procedure,SYMBOL])
   original=(directory/(SYMBOL+'.rs')).read_text();observed,rust=observer(original,rows,entry)
   (directory/'generated-original.rs').write_text(original);(directory/'generated-observed.rs').write_text(observed);(directory/'observer.rs').write_text(rust)
   (directory/'observer-companion.diff').write_text(''.join(difflib.unified_diff(original.splitlines(True),observed.splitlines(True),fromfile='generated-original.rs',tofile='generated-observed.rs')))
   for mode in ['0','3']:
    obj=directory/('O'+mode+'.o');binary=directory/('O'+mode+'.bin');owned.extend([obj,binary])
    command(identity+'-O'+mode+'-clang',[shutil.which('clang'),'-std=c11','-O'+mode,'-fexceptions','-fPIC','-I',CORE/'runtime','-c',directory/(SYMBOL+'.c'),'-o',obj])
    command(identity+'-O'+mode+'-rustc',[shutil.which('rustc'),'--edition=2021','-C','opt-level='+mode,'-Dwarnings',directory/'observer.rs','-C','link-arg='+str(obj),'-o',binary]);report['counts']['builds']+=1
    for i,row in enumerate(rows):
     result=json.loads(command(identity+'-O'+mode+'-'+row['id'],[binary,str(i)]));ok=row['expected']['status']=='returned';value=row['expected']['value'];trace=row.get('expected_native_callback_trace',row.get('expected_callback_trace'))
     expected={'safe':{'ok':ok,'value':value},'raw':{'ok':ok,'word':value if ok else 0},'safe_trace':trace,'raw_trace':trace,'unchanged_projected_input':True}
     cohort='static' if i<len(static) else 'dynamic';report['observations'].append({'unit':identity,'mode':'O'+mode,'id':row['id'],'cohort':cohort,'actual':result,'expected':expected,'raw_false_word_inactive':not ok});save();equal(result,expected,identity+' native mismatch')
     for boundary in ['safe','raw']:report['counts']['native_'+cohort+'_'+boundary]+=1
   print('passed '+identity,flush=True);save()
  report['head_end']=command('head-end',['git','rev-parse','HEAD']).strip();report['status']='passed'
 except BaseException as e:report['status']='failed';report['error']=str(e);save();raise
 finally:
  active=run_process(['ps','-eo','pid,args'],timeout=10).stdout
  competing=[line for line in active.splitlines() if any(str(p) in line for p in owned) and ('rustc ' in line or 'clang ' in line)]
  report['cleanup']={'active_owned_compilers':competing,'removed':[],'summed_file_lengths':0}
  if not competing:
   for path in owned:
    if path.is_file():size=path.stat().st_size;report['cleanup']['summed_file_lengths']+=size;report['cleanup']['removed'].append({'path':str(path),'bytes':size});path.unlink()
  save()
 print(json.dumps({'status':report['status'],'counts':report['counts'],'cleanup':report['cleanup']['summed_file_lengths'],'report':str(report_path)}),flush=True)


if __name__=='__main__':main()
