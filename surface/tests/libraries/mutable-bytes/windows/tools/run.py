"""Four normal mutable-byte tool histories; no program runtime."""
import argparse,json,shutil,subprocess,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[6];sys.path.insert(0,str(ROOT))
from surface.tests.cross_layer.processes import run_process
p=argparse.ArgumentParser();p.add_argument('--lake',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args();out=a.output.resolve()
if not out.is_relative_to(Path('/tmp')) or out==Path('/tmp'):raise ValueError('dedicated /tmp output required')
out.mkdir();work=out/'work';work.mkdir();here=ROOT/'surface/tests/libraries/mutable-bytes/windows';plan=json.loads((here/'tools/CASES.json').read_text());packet=json.loads((here/'CASES.json').read_text())
for source,name in [(here/'candidate.vive','source.vive'),(here.parent/'provider.vive','provider.vive')]:shutil.copy2(source,work/name)
for source,name in [(Path(__file__),'producer.py'),(here/'tools/CASES.json','CASES.json'),(here/'CASES.json','parent-CASES.json')]:shutil.copy2(source,out/name)
head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip();report={'status':'running','head':head,'commands':[],'events':[],'snapshots':{},'native_program_observations':0,'limits':'Tool checking/edit/freshness only; no post-edit runtime or complete-agent claim'}
def require(ok,why):
 if not ok:raise ValueError(why)
def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
opts=['--core-library',str(work/'provider.vive'),'--core-query','compiled','--lake',str(a.lake.resolve(strict=True))]
def files():return {n:(work/n).read_text() for n in ['source.vive','provider.vive']}
def call(label,args,code=0):
 argv=[sys.executable,*map(str,args),*opts];r=run_process(argv,cwd=ROOT,timeout=180);report['commands'].append(dict(label=label,argv=argv,returncode=r.returncode,stdout=r.stdout,stderr=r.stderr));save();require(r.returncode==code,label+': '+r.stderr);return json.loads(r.stdout if code==0 else r.stderr)
def cli(label,action,*more,code=0):return call(label,[ROOT/'surface/vive',*action,work/'source.vive','--entry','loop_window',*more],code)
def context(label):
 x=call(label,['-m','surface.tools.context',work/'source.vive','--entry','loop_window','--dependencies','--format','structured']);require(x['profile']=='scalar-0-mutable-bytes' and x['validation']=='surface-check-passed','context profile');require(x['functions']['loop_window']['parameters']==[['input','Bytes','edit'],['first','Index'],['last','Index'],['count','Count'],['value','Value']],'exact edit params');return x
try:
 initial=files();check=cli('check',['check']);require(check['status']=='checked','check')
 for entry,expected in packet['api_literals'].items():require(call(entry+'-api',[ROOT/'surface/vive','api',work/'source.vive','--entry',entry])==expected,'exact API '+entry)
 report['events'].append('T01-check-and-all-APIs');original=context('original-context');require('store_byte' in original['functions'],'dependency closure');report['snapshots']['original']={'context':original,'files':files()};require(files()==initial,'read-only mutation');report['events'].append('T02-mutable-context');inspected=cli('inspect',['edit','inspect']);body=out/'body.txt';body.write_text(plan['events'][2]['body']);result=cli('apply',['edit','apply'],'--expect',inspected['revision'],'--body-file',body);require(result['status']=='applied','apply status');require(files()['provider.vive']==initial['provider.vive'] and files()['source.vive']!=initial['source.vive'],'physical source edit');require(cli('edited-api',['api'])==packet['api_literals']['loop_window'],'API changed with body');fresh=context('edited-context');require(fresh['revision']!=original['revision'] and 'return Ok(count);' in fresh['functions']['loop_window']['body'],'fresh context');report['snapshots']['edited']={'context':fresh,'files':files()};report['events'].append('T03-valid-body-edit');before=files();stale=cli('stale',['edit','apply'],'--expect',inspected['revision'],'--body-file',body,code=2);require(stale['code']=='E_STALE' and files()==before,'stale mutation/refusal');report['events'].append('T04-stale-edit-refusal');require(subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()==head,'HEAD guard');report['status']='passed';save();print(json.dumps({'status':'passed','events':4,'cli_commands':len(report['commands'])}))
except Exception as e:report.update(status='failed',error=str(e));save();raise
