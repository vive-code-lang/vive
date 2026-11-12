"""Replay frozen sequential resource histories through actual Core and native tools."""
from pathlib import Path
import argparse, json, subprocess, shutil, os, sys
cli=argparse.ArgumentParser(description=__doc__)
cli.add_argument('output',type=Path)
cli.add_argument('--root',type=Path,default=Path(__file__).resolve().parents[5])
cli.add_argument('--baseline', action='store_true', help='run the explicit while control instead of count helpers')
cli.add_argument('--lake',type=Path,required=True)
cli.add_argument('--cc',default=shutil.which('clang'))
args=cli.parse_args()
R=args.root.resolve();C=R/'core';P=R/'surface/tests/collections/counted/sequential'
O=args.output.resolve();O.mkdir(exist_ok=False)
lake=args.lake.resolve();cc=Path(args.cc).resolve()
env={**os.environ,'PATH':str(lake.parent)+os.pathsep+os.environ['PATH']}
packet=json.loads((P/'CASES.json').read_text());histories=packet['histories']
identity='P02-sequential-explicit-while-control' if args.baseline else 'P01-sequential-public-count-helpers'
item=next(p for p in packet['accepted'] if p['id']==identity)
base=subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip()
report={'status':'running','base':base,'case':identity, 'working_changes':subprocess.check_output(['git','status','--porcelain'],cwd=R,text=True).splitlines(),
        'commands':[],'observations':[],'first_failure':None,'retired_binaries':[]}
def save(): (O/'report.json').write_text(json.dumps(report,indent=2)+'\n')
def run(label,argv,stdin=None):
 head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip()
 if head!=base: raise RuntimeError('shared HEAD advanced during replay')
 argv=list(map(str,argv))
 p=subprocess.run(argv,cwd=C,env=env,input=stdin,text=True,capture_output=True,timeout=180)
 (O/(label+'.stdout')).write_text(p.stdout);(O/(label+'.stderr')).write_text(p.stderr)
 report['commands'].append({'label':label,'argv':argv,'cwd':str(C),'returncode':p.returncode})
 if stdin is not None:(O/(label+'.stdin')).write_text(stdin)
 save()
 if p.returncode or p.stderr:raise RuntimeError(label+': '+p.stderr[-1200:])
 return p.stdout
# Only ABI encoding and manual packet forecasts determine expectations.
def words(h):
 result=h['expected']['result']
 return [] if result is None else [0 if result[0]=='Ok' else 1,result[1]]
def reference(h):
 e=h['expected'];return {'status':e['status'],'words':words(h),
   'allocation_attempts':len(e['requests']),'elements_held':0,'fault':None}
def native(h):
 e=h['expected'];w=words(h)
 return {'status':e['status'],'words':w,'allocation_attempts':len(e['requests']),
   'requested_bytes':e['requests'],'successful_allocations':e['successful_allocations'],
   'released_blocks':e['released_blocks'],'live_blocks':e['live_blocks'],
   'physical_outputs':w if e['status']=='returned' else [987654321,987654322]}
try:
 save()
 for strategy in ('inline','shared'):
  folder=O/strategy;folder.mkdir()
  for name,source in item['files'].items():shutil.copyfile(P/source,folder/name)
  core=folder/'lowered.vive';label=strategy
  run(label+'-emit',[sys.executable,'-B',R/'surface/vive','emit-core-export',folder/'source.vive',
   '--entry','run','--calls',strategy,'--core-library',C/'std/owned_vector.vive',
   '--lake',lake,'--core-query','compiled','--output',core])
  run(label+'-check',[C/'.lake/build/bin/vive','check',core])
  operands=[','.join(map(str,h['inputs']))+'/'+str(h['deny_allocation']) for h in histories]
  rows=[json.loads(s) for s in run(label+'-reference',[lake,'env','lean','--run',
    R/'surface/tests/collections/vector/Reference.lean',core,*operands]).splitlines()]
  report['observations'].append({'label':label,'target':'Reference','rows':rows,
    'expected':[reference(h) for h in histories],'passed':rows==[reference(h) for h in histories]});save()
  if rows!=[reference(h) for h in histories]:raise RuntimeError(label+' Reference mismatch')
  (folder/'unit.c').write_text(run(label+'-export',[C/'.lake/build/bin/nativeC','export',core,'surface_export','vive_sequential']))
  shutil.copyfile(Path(__file__).with_name('observer.c'),folder/'observer.c')
  tape=''.join(' '.join(map(str,h['inputs']+[h['deny_allocation']]))+'\n' for h in histories)
  for opt in ('O0','O2'):
   binary=folder/opt
   run(label+'-'+opt+'-compile',[cc,'-std=c11','-'+opt,'-I',C/'runtime',folder/'observer.c','-o',binary])
   rows=[json.loads(s) for s in run(label+'-'+opt,[binary],tape).splitlines()]
   report['observations'].append({'label':label,'target':opt,'rows':rows,
      'expected':[native(h) for h in histories],'passed':rows==[native(h) for h in histories]});save()
   if rows!=[native(h) for h in histories]:raise RuntimeError(label+' '+opt+' native mismatch')
   binary.unlink();report['retired_binaries'].append(str(binary));save()
 report['status']='passed';save()
except BaseException as e:
 report.update(status='failed',first_failure=repr(e));save();raise
