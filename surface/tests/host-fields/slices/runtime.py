#!/usr/bin/env python3
"""Bounded nested-host replay using existing one-hop process/ABI helpers."""
import argparse,difflib,hashlib,importlib.util,json,re,shutil,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[4]
spec=importlib.util.spec_from_file_location('host_runtime',ROOT/'surface/tests/host-fields/runtime.py')
common=importlib.util.module_from_spec(spec);spec.loader.exec_module(common)
require,equal,run_process=common.require,common.equal,common.run_process
CORE=ROOT/'core';HERE=ROOT/'surface/tests/host-fields/slices';PRIVATE=Path(__file__).parent
FREEZE='18ba4e5b2';SYMBOL='vive_host_slice_worker'


def host_input(name,data,schemas):
 def value(ty,data):
  kind=ty['kind']
  if kind=='host-record':return host_input(ty['name'],data,schemas)
  if kind=='host-slice':return {'kind':'slice','items':[value(ty['element'],item) for item in data]}
  return {'kind':{'word':'word','bool':'boolean','str':'text'}[kind],'value':data}
 return {'kind':'record','name':name,'fields':[value(f['type'],data[f['name']]) for f in schemas[name]['fields']]}


def host_closure(root,schemas):
 seen=set()
 def visit(ty):
  if ty['kind']=='host-slice':visit(ty['element'])
  elif ty['kind']=='host-record' and ty['name'] not in seen:
   seen.add(ty['name'])
   for field in schemas[ty['name']]['fields']:visit(field['type'])
 visit({'kind':'host-record','name':root});return seen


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
 def leaf(data):
  seq=data.get('value_sequence',[data.get('value',0)]*2)
  return 'LeafData{value:'+str(data.get('value',0))+'u64,ready:'+str(data['ready']).lower()+',dynamic:'+str('value_sequence' in data).lower()+',sequence:['+','.join(str(v)+'u64' for v in seq)+']}'
 for row in rows:
  host=row['host'];conditions=[]
  for c in host.get('conditions',[]):conditions.append('ConditionData{fields:&['+','.join(json.dumps(t) for t in c['fields'])+'],desc:'+str(c['desc']).lower()+'}')
  left=[leaf(r) for r in host.get('rows',[])];right=[leaf(r) for r in host.get('mirrors',[])]
  dynamic=any('value_sequence' in r for r in host.get('rows',[]))
  literals.append('Case{n:'+str(row['inputs'][0])+'u64,conditions:&['+','.join(conditions)+'],rows:&['+','.join(left)+'],mirrors:&['+','.join(right)+'],dynamic:'+str(dynamic).lower()+'},')
 if 'type Order;' in original:
  impl="""type Order=Order;
 fn order_conditions<'call>(x:&'call Order)->&'call[Condition]{x.trace.record(1,0);&x.conditions}
 type Condition=Condition;
 fn condition_fields<'call>(x:&'call Condition)->&'call[String]{x.trace.record(2,0);&x.fields}
 fn condition_desc<'call>(x:&'call Condition)->bool{x.trace.record(3,u64::from(x.desc));x.desc}"""
  argument='&order'
 else:
  impl="""type Store=Store;
 fn store_rows<'call>(x:&'call Store)->&'call[Row]{x.trace.record(4,0);&x.rows}
 fn store_mirrors<'call>(x:&'call Store)->&'call[Twin]{x.trace.record(7,0);&x.mirrors}
 type Row=Row;
 fn row_value<'call>(x:&'call Row)->u64{let value=if x.data.dynamic{let n=x.cursor.get();assert!(n<2,"value sequence exhausted");x.cursor.set(n+1);x.data.sequence[n]}else{x.data.value};x.trace.record(5,value);value}
 fn row_ready<'call>(x:&'call Row)->bool{x.trace.record(6,u64::from(x.data.ready));x.data.ready}
 type Twin=Twin;
 fn twin_value<'call>(x:&'call Twin)->u64{x.trace.record(8,x.data.value);x.data.value}
 fn twin_ready<'call>(x:&'call Twin)->bool{x.trace.record(9,u64::from(x.data.ready));x.data.ready}"""
  argument='&store'
 rust=(PRIVATE/'observer.rs.in').read_text().replace('@HOST_IMPL@',impl).replace('@ARG@',argument).replace('@CASES@','\n'.join(literals))
 return observed,rust


def main():
 parser=argparse.ArgumentParser()
 parser.add_argument('--phase',choices=['baseline','candidate'],required=True)
 parser.add_argument('--output',type=Path,required=True)
 parser.add_argument('--lake',type=Path,required=True)
 args=parser.parse_args();OUT=args.output.resolve();LAKE=args.lake.resolve()
 OUT.mkdir(exist_ok=True);report_path=OUT/(args.phase+'-report.json');require(not report_path.exists(),'preserve prior report/failure; reviewed resume required')
 if args.phase=='candidate':require(json.loads((OUT/'baseline-report.json').read_text())['status']=='passed','baseline not passed')
 cases=json.loads((HERE/'CASES.json').read_text());schemas={}
 report={'schema':'host-slice-runtime/1','phase':args.phase,'freeze':FREEZE,'status':'running','commands':[],'units':[],'observations':[],
  'counts':{'reference':0,'native_static_safe':0,'native_static_raw':0,'native_dynamic_safe':0,'native_dynamic_raw':0,'builds':0},
  'limits':['By-value public ABI; inactive false word0 is not Source payload; original reused sentinel forecasts retained/inapplicable.',
   'Fourteen manual static rows and two explicitly reused native leaf-effect values; disclosed Pos3 guard after receiver and dynamic adapter Err-to-trap normalization.',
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
  frozen_cases=json.loads(command('freeze-cases',['git','show',FREEZE+':surface/tests/host-fields/slices/CASES.json']))
  for key in ['entries','domains','behaviors','native_only_effect_controls']:equal(cases[key],frozen_cases[key],'frozen runtime CASES changed: '+key)
  for file in ['runtime.py','observer.rs.in']:shutil.copyfile(PRIVATE/file,OUT/('producer-'+args.phase+'-'+file))
  frozen_root=OUT/'frozen-layout';frozen=frozen_root/'surface/tests/host-fields/slices';frozen.mkdir(parents=True,exist_ok=True)
  host_source=frozen_root/'core/bench/defradb-ordering/host.vive';host_source.parent.mkdir(parents=True,exist_ok=True)
  host_text=command('freeze-real-host',['git','show',FREEZE+':core/bench/defradb-ordering/host.vive'])
  if host_source.exists():equal(host_source.read_text(),host_text,'real imported host input changed')
  else:host_source.write_text(host_text)
  for name in ['provider.vive','direct-core.vive','accessor.vive','candidate.vive']:
   text=command('freeze-'+name,['git','show',FREEZE+':surface/tests/host-fields/slices/'+name]);path=frozen/name
   if path.exists():equal(path.read_text(),text,'frozen input changed')
   else:path.write_text(text)
  provider=frozen/'provider.vive';command('provider-admit',[CORE/'.lake/build/bin/vive','check',provider])
  report['provider_snapshot']=json.loads(command('provider-snapshot',[CORE/'.lake/build/bin/declarations','--snapshot',provider]))
  schemas={n['name']:{'name':n['name'],'fields':[{'name':f['name'],'type':f['ty']} for f in n['fields']],'hostView':True} for n in report['provider_snapshot']['interface']['nominals'] if n.get('hostView') is True}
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
    roots=host_closure(shape['root'],schemas)
    expected={'profile':'scalar-0-readonly-host','module':'host_slice_accessors' if kind=='accessor' else 'host_slice_paths','domains':{'Wide':[0,63]},'hosts':[r for name,r in schemas.items() if name in roots],
     'functions':{entry:{'parameters':[[shape['parameter'],{'host':shape['root']}],['n','Wide']],'result':'Wide','access':{shape['parameter']:'view'}}}}
    expected['fingerprint']=hashlib.sha256(json.dumps(expected,sort_keys=True,separators=(',',':')).encode()).hexdigest();equal(api,expected,'selected API differs')
    command(identity+'-emit',[sys.executable,ROOT/'surface/vive','emit-core-export',frozen/(kind+'.vive'),'--entry',entry,'--calls',style,'--export-name','surface_export','--output',source,'--map',directory/'source-map.json',*options])
   command(identity+'-admit',[CORE/'.lake/build/bin/vive','check',source]);unit={'id':identity,'source':str(source)};report['units'].append(unit)
   static=[r for r in cases['behaviors'] if r['entry']==entry];dynamic=cases['native_only_effect_controls'] if entry=='repeated' else [];rows=static+dynamic
   tape=[{'id':r['id'],'procedure':procedure,'inputs':[host_input(shape['root'],r['host'],schemas),{'kind':'word','value':r['inputs'][0]}]} for r in static]
   tape_path=directory/'reference-inputs.json';tape_path.write_text(json.dumps(tape,indent=2)+'\n')
   actual=json.loads(command(identity+'-reference',[LAKE,'env','lean','--run',ROOT/'surface/tests/host-ordering/HostReference.lean',source,tape_path],CORE))
   expected=[{'id':r['id'],'ok':r['expected']['status']=='returned','words':r['expected_reference']['words'],'fault':None,'allocations':0,'owners_created':0,'owners_released':[],'elements_held':0,'byte_regions':r['expected_reference']['byte_regions']} for r in static]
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
