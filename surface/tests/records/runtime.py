"""Actual scalar-record Source/Core/Reference/native replay; no expected compiler output."""
from pathlib import Path
import argparse,json,subprocess,os,shutil,sys
cli=argparse.ArgumentParser(description=__doc__)
cli.add_argument('output',type=Path);cli.add_argument('--lake',type=Path,required=True)
cli.add_argument('--packet',type=Path,default=Path(__file__).resolve().parent);cli.add_argument('--observer',type=Path,default=Path(__file__).with_name('observer.c'))
args=cli.parse_args();R=Path(__file__).resolve().parents[3];C=R/'core';P=args.packet.resolve();O=args.output.resolve();O.mkdir(exist_ok=False)
lake=args.lake.resolve();env={**os.environ,'PATH':str(lake.parent)+os.pathsep+os.environ['PATH']};cc=shutil.which('clang')
packet=json.loads((P/'CASES.json').read_text());report={'status':'running','base':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),'working_changes':subprocess.check_output(['git','status','--porcelain'],text=True).splitlines(),'commands':[],'observations':[],'first_failure':None}
units = packet.get('accepted') or [
 {'id':Path(source).stem,'source':source,'files':{'source.vive':source}}
 for source in dict.fromkeys(row['source'] for row in packet['behaviors'])]
library_args = (['--core-library',R/packet['core_library'],'--lake',lake,'--core-query','compiled']
                if packet.get('core_library') else [])
def save():(O/'report.json').write_text(json.dumps(report,indent=2)+'\n')
def run(label,argv,stdin=None):
 p=subprocess.run(list(map(str,argv)),cwd=C,env=env,input=stdin,text=True,capture_output=True,timeout=180)
 (O/(label+'.stdout')).write_text(p.stdout);(O/(label+'.stderr')).write_text(p.stderr)
 report['commands'].append({'label':label,'argv':list(map(str,argv)),'returncode':p.returncode});save()
 if p.returncode or p.stderr:raise RuntimeError(label+': '+p.stderr[-1000:])
 return p.stdout
try:
 for strategy in ('inline','shared'):
  for unit in units:
   histories=[row for row in packet['behaviors'] if
              (row.get('accepted')==unit['id'] if 'accepted' in packet else row['source']==unit['source'])]
   if not histories:raise ValueError('unit has no behavior histories: '+unit['id'])
   label=strategy+'-'+unit['id'];folder=O/label;folder.mkdir()
   for destination,source in unit['files'].items():shutil.copyfile(P/source,folder/destination)
   core=folder/'lowered.vive'
   run(label+'-emit',[sys.executable,'-B',R/'surface/vive','emit-core-export',folder/'source.vive','--entry','run','--calls',strategy,'--output',core,*library_args])
   run(label+'-check',[C/'.lake/build/bin/vive','check',core])
   operands=[','.join(map(str,row['inputs']))+'/-1' for row in histories]
   observed=[json.loads(s) for s in run(label+'-reference',[lake,'env','lean','--run',R/'surface/tests/collections/vector/Reference.lean',core,*operands]).splitlines()]
   expected=[row.get('expected_reference',{'status':row['expected']['status'],'words':[] if row['expected']['value'] is None else [row['expected']['value']],'allocation_attempts':0,'elements_held':0,'fault':None}) for row in histories]
   if observed!=expected:raise RuntimeError(label+' Reference mismatch '+repr(observed))
   report['observations'].append({'label':label,'target':'Reference','count':len(observed),'passed':True});save()
   (folder/'unit.c').write_text(run(label+'-export',[C/'.lake/build/bin/nativeC','export',core,'surface_export','vive_records']))
   shutil.copyfile(args.observer.resolve(),folder/'observer.c')
   tape=''.join(' '.join(map(str,row['inputs']))+'\n' for row in histories)
   for opt in ('O0','O2'):
    binary=folder/opt;run(label+'-'+opt+'-compile',[cc,'-std=c11','-'+opt,folder/'observer.c','-I',C/'runtime','-o',binary])
    observed=[json.loads(s) for s in run(label+'-'+opt,[binary],tape).splitlines()]
    if observed!=[row['expected'] for row in histories]:raise RuntimeError(label+' '+opt+' mismatch '+repr(observed))
    report['observations'].append({'label':label,'target':opt,'count':len(observed),'passed':True});binary.unlink();save()
 report['status']='passed';save()
except BaseException as e:
 report.update(status='failed',first_failure=repr(e));save();raise
