#!/usr/bin/env python3
"""Bounded indexed-capture replay using existing one-hop process/ABI helpers."""
import argparse,difflib,hashlib,importlib.util,json,re,shutil,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[5]
spec=importlib.util.spec_from_file_location('host_runtime',ROOT/'surface/tests/host-fields/runtime.py')
common=importlib.util.module_from_spec(spec);spec.loader.exec_module(common)
require,equal,run_process=common.require,common.equal,common.run_process
CORE=ROOT/'core';HERE=ROOT/'surface/tests/host-fields/captures/indexed';PRIVATE=Path(__file__).parent
FREEZE='cf27207da18d28eed03b80d7c616deaa58e2add5';SYMBOL='vive_indexed_host_capture_worker'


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
 def leaf(d):
  seq=d.get('value_sequence',[d['value']]*2)
  return 'LeafData{value:'+str(d['value'])+'u64,ready:'+str(d['ready']).lower()+',dynamic:'+str('value_sequence' in d).lower()+',sequence:['+','.join(str(n)+'u64' for n in seq)+']}'
 for row in rows:
  host=row['host'];mode=1 if 'rows_sequence' in host else (2 if any('value_sequence' in x for x in host['rows']) else 0)
  alternates=host.get('rows_sequence',[[],[]])[1]
  literals.append('Case{n:'+str(row['inputs'][0])+'u64,mode:'+str(mode)+',rows:&['+','.join(leaf(x) for x in host['rows'])+'],alternates:&['+','.join(leaf(x) for x in alternates)+'],mirrors:&['+','.join(leaf(x) for x in host['mirrors'])+'],child:'+leaf(host['child'])+'},')
 rust=(PRIVATE/'observer.rs.in').read_text().replace('@CASES@','\n'.join(literals))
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
 report={'schema':'indexed-host-captures-runtime/1','phase':args.phase,'freeze':FREEZE,'status':'running','commands':[],'units':[],'observations':[],
  'counts':{'reference':0,'native_static_safe':0,'native_static_raw':0,'native_dynamic_safe':0,'native_dynamic_raw':0,'builds':0},
  'limits':['By-value public ABI; inactive false word0 is not Source payload; original reused sentinel forecasts retained/inapplicable.',
   'Sixteen manual static plus two descriptor/leaf effect histories; Source accessor stable VALUE-only and excluded dynamic/trace comparison. Coremanual/candidate exact capture traces, no cleanup callback counter.',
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
  frozen_cases=json.loads(command('freeze-cases',['git','show',FREEZE+':surface/tests/host-fields/captures/indexed/CASES.json']))
  for key in ['entries','domains','behaviors','native_only_effect_controls']:equal(cases[key],frozen_cases[key],'frozen runtime CASES changed: '+key)
  for file in ['runtime.py','observer.rs.in']:shutil.copyfile(PRIVATE/file,OUT/('producer-'+args.phase+'-'+file))
  frozen_root=OUT/'frozen-layout';frozen=frozen_root/'surface/tests/host-fields/captures/indexed';frozen.mkdir(parents=True,exist_ok=True)
  inputs=[(cases['provider']['schema_host']['revision'],cases['provider']['schema_host']['path']),
          (cases['provider']['revision'],cases['provider']['path'])]
  inputs.extend((FREEZE,'surface/tests/host-fields/captures/indexed/'+name) for name in ['direct-core.vive','source-accessors.vive','candidate.vive'])
  for revision,name in inputs:
   text=command('freeze-'+name,['git','show',revision+':'+name]);path=frozen_root/name;path.parent.mkdir(parents=True,exist_ok=True)
   if path.exists():equal(path.read_text(),text,'frozen input changed')
   else:path.write_text(text)
  provider=frozen_root/cases['provider']['path'];command('provider-admit',[CORE/'.lake/build/bin/vive','check',provider])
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
    command(identity+'-check',[sys.executable,ROOT/'surface/vive','check',frozen/('source-accessors.vive' if kind=='accessor' else 'candidate.vive'),*options])
    api=json.loads(command(identity+'-api',[sys.executable,ROOT/'surface/vive','api',frozen/('source-accessors.vive' if kind=='accessor' else 'candidate.vive'),'--entry',entry,*options]))
    roots=host_closure(shape['root'],schemas)
    expected={'profile':'scalar-0-readonly-host','module':'indexed_static_control' if kind=='accessor' else 'indexed_captures','domains':{'Wide':[0,63]},'hosts':[r for name,r in schemas.items() if name in roots],
     'functions':{entry:{'parameters':[[shape['parameter'],{'host':shape['root']}],['n','Wide']],'result':'Wide','access':{shape['parameter']:'view'}}}}
    expected['fingerprint']=hashlib.sha256(json.dumps(expected,sort_keys=True,separators=(',',':')).encode()).hexdigest();equal(api,expected,'selected API differs')
    command(identity+'-emit',[sys.executable,ROOT/'surface/vive','emit-core-export',frozen/('source-accessors.vive' if kind=='accessor' else 'candidate.vive'),'--entry',entry,'--calls',style,'--export-name','surface_export','--output',source,'--map',directory/'source-map.json',*options])
   command(identity+'-admit',[CORE/'.lake/build/bin/vive','check',source]);unit={'id':identity,'source':str(source)};report['units'].append(unit)
   static=[r for r in cases['behaviors'] if r['entry']==entry];dynamic=[r for r in cases['native_only_effect_controls'] if r['entry']==entry] if kind!='accessor' else [];rows=static+dynamic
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
     result=json.loads(command(identity+'-O'+mode+'-'+row['id'],[binary,str(i)]));ok=row['expected']['status']=='returned';value=row['expected']['value'];trace=row['expected_capture_trace']
     expected={'safe':{'ok':ok,'value':value},'raw':{'ok':ok,'word':value if ok else 0},'safe_trace':trace,'raw_trace':trace,'unchanged_projected_input':True}
     trace_checked=kind!='accessor'
     if not trace_checked:
      expected={k:v for k,v in expected.items() if k not in ['safe_trace','raw_trace']}
     compared=result if trace_checked else {k:v for k,v in result.items() if k not in ['safe_trace','raw_trace']}
     cohort='static' if i<len(static) else 'dynamic';report['observations'].append({'unit':identity,'mode':'O'+mode,'id':row['id'],'cohort':cohort,'actual':result,'expected':expected,'trace_checked':trace_checked,'raw_false_word_inactive':not ok});save();equal(compared,expected,identity+' native mismatch')
     for boundary in ['safe','raw']:report['counts']['native_'+cohort+'_'+boundary]+=1
   print('passed '+identity,flush=True);save()
  report['head_end']=command('head-end',['git','rev-parse','HEAD']).strip();equal(report['head_end'],report['head_start'],'guarded HEAD changed');report['status']='passed'
 except BaseException as e:report['status']='failed';report['error']=str(e);save();raise
 finally:
  active=run_process(['ps','-eo','pid,args'],timeout=10).stdout
  competing=[line for line in active.splitlines() if any(str(p) in line for p in owned) and ('rustc ' in line or 'clang ' in line or any(line.split(None,1)[-1].startswith(str(p)) for p in owned))]
  report['cleanup']={'active_owned_compilers':competing,'removed':[],'summed_file_lengths':0}
  if not competing:
   for path in owned:
    if path.is_file():size=path.stat().st_size;report['cleanup']['summed_file_lengths']+=size;report['cleanup']['removed'].append({'path':str(path),'bytes':size});path.unlink()
  save()
 print(json.dumps({'status':report['status'],'counts':report['counts'],'cleanup':report['cleanup']['summed_file_lengths'],'report':str(report_path)}),flush=True)


if __name__=='__main__':main()
