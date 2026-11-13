"""Frozen normal static-forwarding tool histories; only temporary copies mutate."""
from pathlib import Path
import argparse,json,shutil,subprocess,sys
ROOT=Path(__file__).resolve().parents[6];sys.path.insert(0,str(ROOT))
from surface.tests.cross_layer.processes import run_process
p=argparse.ArgumentParser();p.add_argument('--lake',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args();out=a.output.resolve();
if not out.is_relative_to(Path('/tmp')) or out==Path('/tmp'):raise ValueError('dedicated /tmp output required')
out.mkdir(exist_ok=False);work=out/'work';work.mkdir();here=ROOT/'surface/tests/libraries/borrowed-bytes/forwarding'
plan=json.loads((here/'tools/CASES.json').read_text());cases=json.loads((here/'CASES.json').read_text())
for name in ['source.vive','crc32_bytes.vive','provider.vive']:shutil.copy2(here/'packet'/name,work/name)
for source,dest in [(Path(__file__),out/'producer.py'),(here/'tools/CASES.json',out/'CASES.json'),(here/'CASES.json',out/'parent-CASES.json')]:shutil.copy2(source,dest)
head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip();report={'status':'running','head':head,'commands':[],'events':[],'reference':0,'native_program_builds':0,'limits':'Saved CLI histories only, no runtime or whole-agent claim; host compilation disclosed from raw streams'}
def require(ok,why):
 if not ok:raise ValueError(why)
def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
def files():return {n:(work/n).read_text() for n in ['source.vive','crc32_bytes.vive','provider.vive']}
options=['--core-library',str(work/'provider.vive'),'--core-query','compiled','--lake',str(a.lake.resolve(strict=True))]
def run(label,args,code=0):
 r=run_process(list(map(str,[sys.executable,*args,*options])),cwd=ROOT,timeout=180);report['commands'].append(dict(label=label,argv=list(map(str,args)),returncode=r.returncode,stdout=r.stdout,stderr=r.stderr));save();require(r.returncode==code,label+': '+r.stderr);return json.loads(r.stdout if code==0 else r.stderr)
def api(entry,label):
 value=run(label,[ROOT/'surface/vive','api',work/'source.vive','--entry',entry]);require(value==cases['api_literals'][entry],'exact API '+entry);return value
def context(label):
 value=run(label,['-m','surface.tools.context',work/'source.vive','--entry','prefix','--dependencies','--format','structured']);require(value['validation']=='surface-check-passed' and value['revision_scope']=='complete-module-source-graph','context scope');require(set(value['functions'])==set(plan['context']['functions']),'dependency closure');require({f['source'] for f in value['functions'].values()}==set(plan['context']['sources']),'source closure')
 for key in ['declaration','bound_literals','parameters']:require(value['functions']['prefix'][key]==plan['context'][key],'static '+key)
 return value
try:
 initial=files();check=run('check',[ROOT/'surface/vive','check',work/'source.vive','--entry','prefix']);require(check['status']=='checked' and check['core_admission']=='not-run','check scope')
 for entry in ['whole','window','prefix']:api(entry,entry+'-api')
 original=context('original-context');require(files()==initial,'read-only mutation');report['original_context']=original;report['events'].append('T01-read-only');save()
 for action,label in [('inspect','T02-inspect-static'),('apply','T03-apply-static')]:
  args=[ROOT/'surface/vive','edit',action,work/'source.vive','--entry','prefix']
  if action=='apply':
   body=out/'body.txt';body.write_text('{ return crc.whole(input); }');args.extend(['--expect',original['revision'],'--body-file',body])
  result=run(label,args,2);require(result['code']=='E_ENTRY' and files()==initial,'static editor refusal/no mutation');report['events'].append(label);save()
 before,after=plan['dependency_replace_once'];text=(work/'crc32_bytes.vive').read_text();require(text.count(before)==1,'unique dependency edit');(work/'crc32_bytes.vive').write_text(text.replace(before,after,1));fresh=context('changed-context');api('prefix','changed-prefix-api');require(fresh['revision']!=original['revision'],'dependency freshness');require(after in fresh['functions']['crc32_bytes.checksum']['body'],'changed body visible');require(files()['source.vive']==initial['source.vive'] and files()['provider.vive']==initial['provider.vive'],'wrong file edited');report['changed_context']=fresh;report['events'].append('T04-dependency-change');require(len(report['commands'])==9,'command count');require(subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()==head,'HEAD guard');report['status']='passed';save();print(json.dumps({'status':'passed','events':4,'cli_commands':9}))
except Exception as e:report.update(status='failed',error=str(e));save();raise
