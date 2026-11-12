#!/usr/bin/env python3
"""Record current contextual-constant defects separately from corrected conformance."""
import argparse,importlib.util,json,os,re,shutil,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[4];CORE=ROOT/'core';PRIVATE=Path(__file__).parent
INPUT='e2675b235';CONTROL='75e676a7c';COMPAT='482d812ae7f94df4fdbd1981d0cccb747816b4df';BASE='surface/tests/numeric/contextual-literals/'
spec=importlib.util.spec_from_file_location('common',ROOT/'surface/tests/host-fields/runtime.py');common=importlib.util.module_from_spec(spec);spec.loader.exec_module(common)
require,equal,run_process=common.require,common.equal,common.run_process
ENV={**os.environ,'RUSTUP_AUTO_INSTALL':'0'};SENTINEL=987654321
DEFECTS={'A1','A10','AL1','P2','P4','PL2'}


def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--phase',choices=['baseline','candidate'],required=True);parser.add_argument('--lake',type=Path,required=True);parser.add_argument('--output',type=Path,required=True);parser.add_argument('--numeric-baseline',type=Path,required=True)
 args=parser.parse_args();out=args.output.resolve();out.mkdir(exist_ok=True);lake=args.lake.resolve();receipt=out/(args.phase+'-report.json');require(not receipt.exists(),'preserve previous report/first failures')
 if args.phase=='candidate':require(json.loads((out/'baseline-report.json').read_text())['status']=='baseline-defect-recorded','controlled baseline must complete first')
 report={'schema':'contextual-literal-runtime/1','phase':args.phase,'status':'running','commands':[],'units':[],'observations':[],
  'counts':{'control_reference':0,'source_reference':0,'control_native':0,'source_native':0,'source_reference_mismatches':0,'source_native_mismatches':0,'object_compiles':0,'native_clients':0},
  'limits':['Ten post-model manual cases, separate from earlier full-word/division corpora.','Pre-fix Source mismatches are recorded defects, never conformance passes.','Pure C public output pointer only; no Rust/portable multiplication campaign or new ABI/wire/default/count permission.']};owned=[]
 def save():receipt.write_text(json.dumps(report,indent=2)+'\n')
 def command(label,argv,cwd=ROOT):
  started=time.monotonic();p=run_process(argv,cwd=cwd,timeout=120,env=ENV)
  report['commands'].append({'label':label,'argv':list(map(str,argv)),'cwd':str(cwd),'returncode':p.returncode,'stdout':p.stdout,'stderr':p.stderr,'elapsed':round(time.monotonic()-started,3)});save();require(p.returncode==0,label+' failed\n'+p.stderr);return p.stdout
 def git(rev,path):return command('freeze-'+path,['git','show',rev+':'+path])
 def emit(source,entry,style,directory,name):
  target=directory/'generated.vive';command(name+'-emit',[sys.executable,ROOT/'surface/vive','emit-core-export',source,'--entry',entry,'--calls',style,'--export-name',name,'--output',target,'--map',directory/'source-map.json']);return target
 try:
  report['head_start']=command('head-start',['git','rev-parse','HEAD']).strip();shutil.copyfile(PRIVATE/'runtime.py',out/('producer-'+args.phase+'-runtime.py'))
  report['tools']={name:command('version-'+name,argv,CORE if name=='lean' else ROOT) for name,argv in [('lean',[lake,'env','lean','--version']),('clang',[shutil.which('clang'),'--version'])]}
  cases=json.loads(git(INPUT,BASE+'CASES.json'))['cases'];require(len(cases)==10,'manual post-model count')
  frozen=out/'frozen';frozen.mkdir(exist_ok=True)
  for name,rev,path in [('candidate.vive',INPUT,BASE+'candidate.vive'),('direct-core.vive',CONTROL,BASE+'direct-core.vive'),('narrow.vive',COMPAT,'surface/tests/numeric/full-word/narrow-control.vive')]:
   target=frozen/name;text=git(rev,path)
   if target.exists():require(target.read_text()==text,'frozen bytes changed')
   else:target.write_text(text)
  for style in ['inline','shared']:
   for entry in ['add','product','difference']:
    identity='narrow_'+style+'_'+entry;directory=out/(args.phase+'-'+identity);directory.mkdir();core=emit(frozen/'narrow.vive',entry,style,directory,identity)
    api=command(identity+'-api',[sys.executable,ROOT/'surface/vive','api',frozen/'narrow.vive','--entry',entry]);(directory/'api.json').write_text(api)
    previous=args.numeric_baseline.resolve()/('baseline-'+identity)
    require(core.read_bytes()==(previous/'generated.vive').read_bytes(),'old arithmetic Core bytes changed');require(api==(previous/'api.json').read_text(),'old small API bytes changed')
    if args.phase=='candidate':
     before=out/('baseline-'+identity);require(core.read_bytes()==(before/'generated.vive').read_bytes(),'pre-fix narrow Core bytes changed');require(api==(before/'api.json').read_text(),'pre-fix small API bytes changed')
  units=[];entries=['add','add_left','product','product_left']
  specs=[('control', 'authored', entry) for entry in entries] if args.phase=='baseline' else []
  specs.extend(('source',style,entry) for style in ['inline','shared'] for entry in entries)
  for kind,style,entry in specs:
   identity=kind+'_'+style+'_'+entry;directory=out/(('candidate-' if args.phase=='candidate' else '')+identity);directory.mkdir();rows=[r for r in cases if r['entry']==entry]
   procedure='core_'+entry;source=frozen/'direct-core.vive'
   if kind=='source':
    procedure=identity;source=emit(frozen/'candidate.vive',entry,style,directory,identity)
    api=json.loads(command(identity+'-api',[sys.executable,ROOT/'surface/vive','api',frozen/'candidate.vive','--entry',entry]))
    expected={'profile':'scalar-0','module':'contextual_literals','domains':{'Small':[0,10]},'functions':{entry:{'parameters':[['n','Small']],'result':'Small'}}}
    import hashlib
    expected['fingerprint']=hashlib.sha256(json.dumps(expected,sort_keys=True,separators=(',',':')).encode()).hexdigest();equal(api,expected,'small API/fingerprint changed')
   command(identity+'-admit',[CORE/'.lake/build/bin/vive','check',source]);snapshot=json.loads(command(identity+'-snapshot',[CORE/'.lake/build/bin/declarations','--snapshot',source]));proc=next(p for p in snapshot['interface']['procedures'] if p['name']==procedure)
   equal([{k:f[k] for k in ['ty','entry','ok','err']} for f in proc['formals']],[{'ty':{'kind':'word'},'entry':True,'ok':True,'err':True},{'ty':{'kind':'word'},'entry':False,'ok':True,'err':False}],'public word masks changed')
   tape=[{'id':r['id'],'procedure':procedure,'inputs':[{'kind':'word','value':r['inputs'][0]}]} for r in rows];tape_path=directory/'reference-inputs.json';tape_path.write_text(json.dumps(tape,indent=2)+'\n')
   actual=json.loads(command(identity+'-reference',[lake,'env','lean','--run',ROOT/'surface/tests/host-ordering/HostReference.lean',source,tape_path],CORE))
   expected=[{'id':r['id'],'ok':r['expected']['status']=='ok','words':[] if r['expected']['status']=='trap' else[r['expected']['value']],
    'fault':None,'allocations':0,'owners_created':0,'owners_released':[],'elements_held':0,'byte_regions':[]} for r in rows]
   bad=[a['id'] for a,b in zip(actual,expected) if a!=b];expected_bad=[r['id'] for r in rows if r['id'] in DEFECTS] if args.phase=='baseline' and kind=='source' else[]
   report['units'].append({'id':identity,'kind':kind,'style':style,'entry':entry,'reference':{'actual':actual,'expected_manual':expected,'mismatch_ids':bad}});save();require(len(actual)==len(expected) and bad==expected_bad,identity+' unexpected Reference defect pattern')
   report['counts'][kind+'_reference']+=len(rows);report['counts']['source_reference_mismatches']+=len(bad)
   symbol='vive_'+identity;c=command(identity+'-export',[CORE/'.lake/build/bin/nativeC','export',source,procedure,symbol]);(directory/'unit.c').write_text(c)
   match=re.search(r'\bbool\s+'+re.escape(symbol)+r'\s*\(([^)]*)\)',c);require(match is not None,'public C export missing');formals=[x.strip() for x in match[1].split(',')]
   require(len(formals)==2 and 'uint64_t' in formals[0] and '*' not in formals[0] and 'uint64_t' in formals[1] and '*' in formals[1],'public C pointer ABI changed')
   units.append({'id':identity,'kind':kind,'rows':rows,'c':directory/'unit.c','reference':actual})
  driver=out/(args.phase+'-observer.c');declarations=[];calls=[];manual=[];ref_projection=[]
  for unit in units:
   declarations.append('extern bool vive_'+unit['id']+'(uint64_t,uint64_t*);')
   for row,ref in zip(unit['rows'],unit['reference']):
    calls.append('{uint64_t output=UINT64_C(987654321);bool ok=vive_'+unit['id']+'(UINT64_C('+str(row['inputs'][0])+'),&output);printf("{\\"unit\\":\\"'+unit['id']+'\\",\\"id\\":\\"'+row['id']+'\\",\\"ok\\":%s,\\"value\\":",ok?"true":"false");if(ok)printf("%" PRIu64,output);else printf("null");printf(",\\"physical_output\\":%" PRIu64 "}\\n",output);}')
    ok=row['expected']['status']=='ok';value=row['expected'].get('value')
    manual.append({'unit':unit['id'],'id':row['id'],'ok':ok,'value':value,'physical_output':value if ok else SENTINEL})
    value=ref['words'][0] if ref['ok'] else None
    ref_projection.append({'unit':unit['id'],'id':row['id'],'ok':ref['ok'],'value':value,'physical_output':value if ref['ok'] else SENTINEL})
  driver.write_text('#include <stdint.h>\n#include <stdbool.h>\n#include <inttypes.h>\n#include <stdio.h>\n'+'\n'.join(declarations)+'\nint main(void){\n'+'\n'.join(calls)+'\nreturn 0;}\n')
  for mode in ['0','3']:
   objects=[]
   for unit in units:
    obj=out/(args.phase+'-O'+mode+'-'+unit['id']+'.o');objects.append(obj);owned.append(obj)
    command(unit['id']+'-O'+mode+'-compile',[shutil.which('clang'),'-std=c11','-O'+mode,'-fexceptions','-fPIC','-I',CORE/'runtime','-c',unit['c'],'-o',obj]);report['counts']['object_compiles']+=1
   binary=out/(args.phase+'-O'+mode+'.bin');owned.append(binary);command('O'+mode+'-link',[shutil.which('clang'),'-std=c11','-O'+mode,driver,*objects,'-o',binary]);report['counts']['native_clients']+=1
   actual=[json.loads(line) for line in command('O'+mode+'-run',[binary]).splitlines()]
   equal(actual,ref_projection,'native differs from actual checked Core graph/output activity')
   bad=[(a['unit'],a['id']) for a,b in zip(actual,manual) if a!=b]
   wanted=[(u['id'],r['id']) for u in units if u['kind']=='source' for r in u['rows'] if r['id'] in DEFECTS] if args.phase=='baseline' else[]
   report['observations'].append({'mode':'O'+mode,'actual':actual,'expected_manual':manual,'mismatch_ids':bad});save();equal(bad,wanted,'unexpected native defect pattern')
   for unit in units:report['counts'][unit['kind']+'_native']+=len(unit['rows'])
   report['counts']['source_native_mismatches']+=len(bad)
  report['head_end']=command('head-end',['git','rev-parse','HEAD']).strip();require(report['head_start']==report['head_end'],'guarded HEAD changed');report['status']='baseline-defect-recorded' if args.phase=='baseline' else 'passed'
 except BaseException as error:report['status']='failed';report['error']=str(error);save();raise
 finally:
  processes=run_process(['ps','-eo','pid,args'],timeout=10).stdout
  busy=[line for line in processes.splitlines() if any(str(p) in line for p in owned) and ('clang ' in line or any(line.split(None,1)[-1].startswith(str(p)) for p in owned))]
  report['cleanup']={'active_owned_consumers':busy,'removed':[],'summed_file_lengths':0}
  if not busy:
   for path in owned:
    if path.is_file():size=path.stat().st_size;report['cleanup']['removed'].append({'path':str(path),'bytes':size});report['cleanup']['summed_file_lengths']+=size;path.unlink()
  save()
 print(json.dumps({'status':report['status'],'counts':report['counts'],'cleanup':report['cleanup']['summed_file_lengths'],'report':str(receipt)}),flush=True)


if __name__=='__main__':main()
