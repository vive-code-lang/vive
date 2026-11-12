#!/usr/bin/env python3
"""Finite captured-root ordering replay using existing literal/host observers."""
import argparse,importlib,json,os,shutil,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[4];sys.path.insert(0,str(ROOT));CORE=ROOT/'core'
e=importlib.import_module('surface.tests.host-ordering.algorithm.evidence')
rt=e.rt;require,same,run_process=e.require,e.same,rt.run_process
HERE=ROOT/'surface/tests/host-ordering/captured';PRIVATE=Path(__file__).parent
MAP_FREEZE='7ddff90dce7ca93d3e6f3b6140e2b4efef5ffd25';SYMBOL='vive_ordering_captured_worker'
ENV={**os.environ,'RUST_MIN_STACK':'16777216','RUSTUP_AUTO_INSTALL':'0'}


def main():
 parser=argparse.ArgumentParser()
 parser.add_argument('--phase',choices=['baseline','candidate'],required=True)
 parser.add_argument('--output',type=Path,required=True)
 parser.add_argument('--lake',type=Path,required=True)
 args=parser.parse_args();OUT=args.output.resolve();LAKE=args.lake.resolve()
 OUT.mkdir(exist_ok=True);report_path=OUT/(args.phase+'-report.json');require(not report_path.exists(),'preserve previous phase/failure')
 if args.phase=='candidate':require(json.loads((OUT/'baseline-report.json').read_text())['status']=='passed','baseline must pass first')
 report={'schema':'ordering-captured-runtime/1','freeze':MAP_FREEZE,'phase':args.phase,'status':'running','commands':[],'units':[],'observations':[],'counts':{'reference':0,'native':0,'builds':0},
 'limits':['All36 exact original4dcb stable immutable histories explicitly reused; no new independent decisions.',
 'No callback-schedule parity, oldlying-getter/refusal/oversized/full-word parity, whole-agent2x, deployment/size/speed/no-copy/native theorem.',
 'Captured-prefix prefetch differs even on empty order; stable values only, no callback/native clear parity.',
 'Safe Optiontuple observer only; no new raw ABI route or caller-output pointer/sentinel claim. Allocator observer scope is the call only.'],
 'environment':{'RUST_MIN_STACK':ENV['RUST_MIN_STACK'],'RUSTUP_AUTO_INSTALL':'0','Cargo':'unused'}}
 owned=[]
 def save():report_path.write_text(json.dumps(report,indent=2)+'\n')
 def command(label,argv,cwd=ROOT):
  start=time.monotonic();p=run_process(argv,cwd=cwd,timeout=180,env=ENV)
  report['commands'].append({'label':label,'argv':list(map(str,argv)),'cwd':str(cwd),'returncode':p.returncode,'stdout':p.stdout,'stderr':p.stderr,'elapsed':round(time.monotonic()-start,3)});save()
  require(p.returncode==0,label+' failed\n'+p.stderr);return p.stdout
 def git_text(rev,path):return command('freeze-'+path,['git','show',rev+':'+path])
 try:
  report['head_start']=command('head-start',['git','rev-parse','HEAD']).strip()
  shutil.copyfile(PRIVATE/'runtime.py',OUT/('producer-'+args.phase+'-runtime.py'))
  report['tools']={name:command('version-'+name,argv,CORE if name=='lean' else ROOT) for name,argv in [('lean',[LAKE,'env','lean','--version']),('rustc',[shutil.which('rustc'),'-vV']),('clang',[shutil.which('clang'),'--version'])]}
  packet=json.loads(git_text(MAP_FREEZE,'surface/tests/host-ordering/captured/CASES.json'))
  behavior=json.loads(git_text(packet['reuse']['revision'],packet['reuse']['path']));require(len(behavior['cases'])==36,'original history count')
  same([r['id'] for r in behavior['cases']],[r['id'] for r in packet['cases']],'history order changed')
  same([r['expected'] for r in behavior['cases']],[r['expected_original'] for r in packet['cases']],'manual decisions changed')
  provider=packet['provider'];controls=packet['controls'];host=provider['schema_host'];candidate={**packet['source'],'revision':MAP_FREEZE}
  predecessor=packet['predecessor'];old_packet=json.loads(git_text(predecessor['revision'],predecessor['packet']));direct=old_packet['source']
  for key in ['provider','reuse','api','cases']:same(packet[key],old_packet[key],'manual/predecessor contract differs: '+key)
  inputs=[(candidate['revision'],candidate['path']),(provider['revision'],provider['path']),(host['revision'],host['path'])]
  inputs.extend([(direct['revision'],direct['path']),(controls['Core_same_six_accessors']['revision'],controls['Core_same_six_accessors']['path'])])
  frozen=OUT/'frozen';frozen.mkdir(exist_ok=True)
  for revision,path in inputs:
   target=frozen/path;target.parent.mkdir(parents=True,exist_ok=True);text=git_text(revision,path)
   if target.exists():same(target.read_text(),text,'frozen input changed')
   else:target.write_text(text)
  provider_path=frozen/provider['path'];old_plan=json.loads(git_text('062c7bfb846537c8f4d7c13666584d65e45c7fb6','surface/tests/host-ordering/source-plan.json'))
  command('provider-admit',[CORE/'.lake/build/bin/vive','check',provider_path])
  report['provider_snapshot']=json.loads(command('provider-snapshot',[CORE/'.lake/build/bin/declarations','--snapshot',provider_path]));rt.check_schema(report['provider_snapshot']['interface'],old_plan)
  shape={'case':'source-owned-ordering','module':'host_algorithm','domain':'Code','domain_high':2,'input_records':['Order','Index'],'input_names':['order','index'],'result':'Reply','outputs':2}
  rows=[{'id':r['id'],'order':r['order'],'index':r['index']} for r in behavior['cases']]
  specifications=[]
  if args.phase=='baseline':
   specifications.append(('CoreA','authored',frozen/controls['Core_same_six_accessors']['path'],controls['Core_same_six_accessors']['entry']))
   kind='direct_fields';source_file=frozen/direct['path']
  else:kind='candidate';source_file=frozen/candidate['path']
  specifications.extend((kind,style,source_file,'surface_export') for style in ['inline','shared'])
  for kind,style,input_source,procedure in specifications:
   identity=kind+'-'+style;directory=OUT/(identity+'-reviewed-tuple');require(not directory.exists(),'preserve prior unit '+identity);directory.mkdir()
   source=input_source
   if kind!='CoreA':
    options=['--core-library',provider_path,'--core-query','compiled','--lake',LAKE]
    command(identity+'-check',[sys.executable,ROOT/'surface/vive','check',input_source,*options])
    api=json.loads(command(identity+'-api',[sys.executable,ROOT/'surface/vive','api',input_source,'--entry','run',*options]));same(api,rt.expected_api(shape,old_plan),'selected public API differs from old manual contract')
    source=directory/'generated.vive';command(identity+'-emit',[sys.executable,ROOT/'surface/vive','emit-core-export',input_source,'--entry','run','--calls',style,'--export-name','surface_export','--output',source,'--map',directory/'source-map.json',*options])
    if kind=='candidate':
     import re
     calls=re.findall(r'^\s*call\s+(\S+)',source.read_text(),re.M)
     forbidden={'ordering_host','core_ordering',*e.SIGNATURES}
     require(not(forbidden&set(calls)),'candidate delegates to old policy/getters')
   command(identity+'-admit',[CORE/'.lake/build/bin/vive','check',source]);snapshot=json.loads(command(identity+'-snapshot',[CORE/'.lake/build/bin/declarations','--snapshot',source]))
   proc=next(p for p in snapshot['interface']['procedures'] if p['name']==procedure)
   same([{k:f[k] for k in ['ty','entry','ok','err']} for f in proc['formals']],
        [{'ty':{'kind':'host-record','name':name},'entry':True,'ok':True,'err':True} for name in ['Order','Index']]+[{'ty':{'kind':'word'},'entry':False,'ok':True,'err':False}]*2,'fresh Core ABI differs')
   require(all(f.get('valueInput') is True for f in proc['formals'][:2]),'root lost val retention')
   unit={'id':identity,'source':str(source),'declaration':proc};report['units'].append(unit)
   tape=[{'id':r['id'],'procedure':procedure,'inputs':[rt.transport.host_order(r['order']),rt.transport.host_index(r['index'])]} for r in rows]
   tape_path=directory/'reference-inputs.json';tape_path.write_text(json.dumps(tape,indent=2,ensure_ascii=False)+'\n')
   actual=json.loads(command(identity+'-reference',[LAKE,'env','lean','--run',ROOT/'surface/tests/host-ordering/HostReference.lean',source,tape_path],CORE));expected=e.reference_expected(behavior)
   unit['reference']={'actual':actual,'expected':expected};save();same(actual,expected,'manual36 Reference mismatch');report['counts']['reference']+=36
   command(identity+'-bind-rust',[CORE/'.lake/build/bin/nativeC','bind-rust',source,directory,procedure,SYMBOL])
   rust=(directory/(SYMBOL+'.rs')).read_text()
   require('fn entry(api: *const HostApi, x0: *const u8, x1: *const u8) -> Output;' in rust,'public entry marshal changed')
   require('f2: u64,' in rust and 'f3: u64,' in rust,'public2word carrier changed')
   require('-> Option<(u64, u64)>' in rust,'safe tuple carrier changed')
   (directory/'generated.rs').write_text(rust);observer=rt.render_observer({**shape,'rows':rows});(directory/'observer.rs').write_text(observer)
   for level in ['0','3']:
    obj=directory/('O'+level+'.o');binary=directory/('O'+level+'.bin');owned.extend([obj,binary])
    command(identity+'-O'+level+'-clang',[shutil.which('clang'),'-std=c11','-O'+level,'-fexceptions','-fPIC','-I',CORE/'runtime','-c',directory/(SYMBOL+'.c'),'-o',obj])
    command(identity+'-O'+level+'-rustc',[shutil.which('rustc'),'--edition=2021','-C','opt-level='+level,'-Dwarnings',directory/'observer.rs','-C','link-arg='+str(obj),'-o',binary]);report['counts']['builds']+=1
    for index,row in enumerate(behavior['cases']):
     actual=json.loads(command(identity+'-O'+level+'-'+row['id'],[binary,str(index)]));expected=e.native_expected(row)
     report['observations'].append({'unit':identity,'mode':'O'+level,'id':row['id'],'actual':actual,'expected':expected});save();same(actual,expected,'manual36 native mismatch');report['counts']['native']+=1
   print('passed '+identity,flush=True);save()
  report['head_end']=command('head-end',['git','rev-parse','HEAD']).strip();same(report['head_end'],report['head_start'],'guarded HEAD changed');report['status']='passed'
 except BaseException as error:report['status']='failed';report['error']=str(error);save();raise
 finally:
  active=run_process(['ps','-eo','pid,args'],timeout=10).stdout;busy=[s for s in active.splitlines() if any(str(p) in s for p in owned) and ('rustc ' in s or 'clang ' in s or any(s.split(None,1)[-1].startswith(str(p)) for p in owned))]
  report['cleanup']={'active_owned_compilers':busy,'removed':[],'summed_file_lengths':0}
  if not busy:
   for path in owned:
    if path.is_file():size=path.stat().st_size;report['cleanup']['removed'].append({'path':str(path),'bytes':size});report['cleanup']['summed_file_lengths']+=size;path.unlink()
  save()
 print(json.dumps({'status':report['status'],'counts':report['counts'],'cleanup':report['cleanup']['summed_file_lengths'],'report':str(report_path)}),flush=True)


if __name__=='__main__':main()
