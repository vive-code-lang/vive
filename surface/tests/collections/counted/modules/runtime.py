"""Replay the frozen #330 histories through actual Core and native tools.

Run with an empty output directory; build Core tools separately with its pinned
Lean toolchain. No compiler outputs supply expected behavior. Binaries are
retired after their last consumer; commands and logs stay in the output tree.
"""
from pathlib import Path
import argparse, json, subprocess, shutil, os, sys
cli=argparse.ArgumentParser(description=__doc__)
cli.add_argument('output', type=Path)
cli.add_argument('--lake', default=shutil.which('lake'))
cli.add_argument('--cc', default=shutil.which('clang'))
cli.add_argument('--packet', type=Path, default=Path(__file__).resolve().parent, help='independent case packet directory')
cli.add_argument('--baseline', action='store_true', help='run only the explicit while control')
args=cli.parse_args()
if not args.lake or not args.cc:
 cli.error('provide --lake and --cc when the tools are absent from PATH')
R=Path(__file__).resolve().parents[5];C=R/'core';P=args.packet.resolve()
O=args.output.resolve();O.mkdir(exist_ok=False)
lake=Path(args.lake).resolve();cc=Path(args.cc).resolve()
env={**os.environ,'PATH':str(lake.parent)+os.pathsep+os.environ['PATH']}
packet=json.loads((P/'CASES.json').read_text());report={'status':'running','commands':[],'observations':[],'first_failure':None}
def save(): (O/'report.json').write_text(json.dumps(report,indent=2)+'\n')
def run(label,args,stdin=None):
 p=subprocess.run(list(map(str,args)),cwd=C,env=env,input=stdin,text=True,capture_output=True,timeout=180)
 (O/(label+'.stdout')).write_text(p.stdout);(O/(label+'.stderr')).write_text(p.stderr)
 report['commands'].append({'label':label,'argv':list(map(str,args)),'returncode':p.returncode});save()
 if p.returncode or p.stderr:raise RuntimeError(label+': '+p.stderr[-1200:])
 return p.stdout
try:
 report['base']=subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip()
 report['working_changes']=subprocess.check_output(['git','diff','--name-only'],cwd=R,text=True).splitlines()
 for strategy in ('inline','shared'):
  for item in packet['accepted']:
   ident=item['id'];
   if args.baseline and ident!='P02-explicit-while-control':continue
   folder=O/(strategy+'-'+ident);folder.mkdir()
   if 'files' in item:files=item['files']
   elif 'source' in item:files={'source.vive':item['source']}
   else:files={'bag.vive':item['bag'],'source.vive':item['client']}
   for name, source in files.items():
    shutil.copyfile(P/source,folder/name)
   histories=[h for h in packet['runtime'] if h['accepted']==ident]
   if not histories:histories=[packet['runtime'][1]]
   label=strategy+'-'+ident;core=folder/'lowered.vive'
   run(label+'-emit',[Path(sys.executable),'-B',R/'surface/vive','emit-core-export',folder/'source.vive','--entry','run','--calls',strategy,'--core-library',C/'std/owned_vector.vive','--lake',lake,'--core-query','compiled','--output',core])
   run(label+'-check',[C/'.lake/build/bin/vive','check',core])
   operands=[','.join(map(str,h['inputs']))+'/'+str(h['deny_allocation']) for h in histories]
   rows=[json.loads(x) for x in run(label+'-reference',[lake,'env','lean','--run',R/packet['reference'],core,*operands]).splitlines()]
   if rows!=[h['reference'] for h in histories]:raise RuntimeError(label+' Reference mismatch '+repr(rows))
   report['observations'].append({'label':label,'target':'Reference','count':len(rows),'passed':True})
   (folder/'unit.c').write_text(run(label+'-export',[C/'.lake/build/bin/nativeC','export',core,'surface_export','vive_vector']))
   shutil.copyfile(R/packet['observer'],folder/'observer.c')
   for opt in ('O0','O2'):
    binary=folder/opt
    run(label+'-'+opt+'-compile',[cc,'-std=c11','-'+opt,'-I',C/'runtime',folder/'observer.c','-o',binary])
    tape=''.join(' '.join(map(str,h['inputs']+[h['deny_allocation']]))+'\n' for h in histories)
    rows=[json.loads(x) for x in run(label+'-'+opt,[binary],tape).splitlines()]
    if rows!=[h['native'] for h in histories]:raise RuntimeError(label+' Native mismatch '+repr(rows))
    report['observations'].append({'label':label,'target':opt,'count':len(rows),'passed':True});binary.unlink()
   save()
 if not report['observations']:raise ValueError('no selected runtime histories')
 report['status']='passed';save()
except BaseException as e:
 report.update(status='failed',first_failure=repr(e));save();raise
