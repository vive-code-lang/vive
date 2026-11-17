"""Actual normal-editor min/restored snapshots; bounded pure scalar replay only.
Reuse base numeric receiver helpers and host. No new implementation, max history,
actor/order/lifecycle/package/cache/cost/native-proof claim is made by this gate.
"""
import argparse
from copy import deepcopy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
BASE=HERE.parent
ROOT=HERE.parents[4]
ORIGINAL='87032dd6d46a63b06922f5a6af6174695d0b0f53'
sys.dont_write_bytecode=True
_spec=importlib.util.spec_from_file_location('_generic_runtime_helpers',BASE/'check.py')
_helpers=importlib.util.module_from_spec(_spec);_spec.loader.exec_module(_helpers)
require,sha,exact=_helpers.require,_helpers.sha,_helpers.exact


def blob(data):return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for n in ('output','lake','cc'):parser.add_argument('--'+n,type=Path,required=True)
    for n in ('revision','tools-source','packet-revision'):parser.add_argument('--'+n,required=True)
    args=parser.parse_args()
    require(args.output.is_absolute() and args.output.resolve().is_relative_to(Path('/tmp')),'fresh absolute /tmp output required')
    out=args.output.resolve();out.mkdir(parents=True,exist_ok=False)
    report=dict(status='preparing',commands=[],editor=[],snapshots={},apis={},reference=[],native=[],retired=[]);owned=[];code=1
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def git(*a):return subprocess.check_output(['git',*a],cwd=ROOT,text=True).strip()
    try:
        require(all(re.fullmatch('[0-9a-f]{40}',v) for v in (args.revision,args.tools_source,args.packet_revision)),'full source/tool/forecast pins required')
        require(git('rev-parse','HEAD')==args.revision and git('rev-parse',args.tools_source)==args.tools_source,'source pin differs')
        require(sys.platform.startswith('linux') and all(p.is_absolute() and p.is_file() for p in (args.lake,args.cc)),'Linux absolute prebuilt Lake/system CC required')
        require(not args.cc.resolve().is_relative_to(ROOT),'system CC required outside repository outputs')
        tools={n:ROOT/'core/.lake/build/bin'/n for n in ('surfaceCompiler','vive','nativeC')}
        tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc,python=Path(sys.executable).resolve())
        observer=ROOT/'surface/tests/host-ordering/HostReference.lean';editor=ROOT/'surface/tools/edit.py';host=BASE/'host.c'
        selected=[HERE/'CASES.json',HERE/'CONTRACT.md',Path(__file__).resolve(),BASE/'candidate.vive',BASE/'CASES.json',BASE/'check.py',host,
                  observer,editor,ROOT/'surface/tools/authored_source.py',ROOT/'surface/vive',ROOT/'core/lean-toolchain',*sorted((ROOT/'core/runtime').rglob('*.h'))]
        blobs={}
        for p in selected:
            rel=p.relative_to(ROOT).as_posix();require(p.read_bytes()==subprocess.check_output(['git','show',args.revision+':'+rel],cwd=ROOT),'tracked input differs: '+rel)
            blobs[rel]=git('rev-parse',args.revision+':'+rel)
        for name in ('CASES.json','CONTRACT.md'):
            rel=(HERE/name).relative_to(ROOT).as_posix();require((HERE/name).read_bytes()==subprocess.check_output(['git','show',args.packet_revision+':'+rel],cwd=ROOT),'frozen editor forecast differs')
        for name in ('candidate.vive','CASES.json'):
            rel=(BASE/name).relative_to(ROOT).as_posix();require((BASE/name).read_bytes()==subprocess.check_output(['git','show',ORIGINAL+':'+rel],cwd=ROOT),'original max packet differs')
        forecast=json.loads((HERE/'CASES.json').read_text());cases=json.loads((BASE/'CASES.json').read_text());body=forecast['bodies']
        original=(BASE/'candidate.vive').read_bytes();require(original.count(body['max'].encode())==1,'one authored max body required')
        intended_min=original.replace(body['max'].encode(),body['min'].encode(),1);revisions={'original':blob(original),'min':blob(intended_min)}
        expected_api=deepcopy(cases['api_literal']);expected_api['fingerprint']=hashlib.sha256(json.dumps(cases['api_literal'],sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()
        rows={'min':forecast['min_positive_literals'],'restored':cases['positive_literals']};entries=list(cases['api_literal']['functions'])
        require(len(rows['min'])==len(rows['restored'])==8 and [(r['entry'],r['inputs']) for r in rows['min']]==[(r['entry'],r['inputs']) for r in rows['restored']],'eight matching original inputs required')
        arities={e:len(cases['api_literal']['functions'][e]['parameters']) for e in entries};require(list(arities.values())==[2,2,2,2,0],'frozen arities differ')
        live_dir=out/'live';live_dir.mkdir();live=live_dir/'candidate.vive';live.write_bytes(original)
        snapshots=out/'snapshots';snapshots.mkdir();(snapshots/'before.vive').write_bytes(original)
        bodies=out/'bodies';bodies.mkdir()
        for name,text in body.items():(bodies/(name+'.body')).write_text(text)
        cli=[tools['python'],editor];target=[live,'--entry','max']
        actions=[('before-inspect',[*cli,'inspect',*target],0),
          ('invalid-apply',[*cli,'apply',*target,'--expect',revisions['original'],'--body-file',bodies/'invalid.body'],2),
          ('min-apply',[*cli,'apply',*target,'--expect',revisions['original'],'--body-file',bodies/'min.body'],0),
          ('stale-restore',[*cli,'apply',*target,'--expect',revisions['original'],'--body-file',bodies/'max.body'],2),
          ('fresh-min-inspect',[*cli,'inspect',*target],0),
          ('fresh-restore',[*cli,'apply',*target,'--expect',revisions['min'],'--body-file',bodies/'max.body'],0),
          ('restored-inspect',[*cli,'inspect',*target],0)]
        cells=[]
        for phase in rows:
            for entry in entries:
                grouped=[r for r in rows[phase] if r['entry']==entry]
                for calls in ('inline','shared'):
                    work=out/phase/entry/calls;work.mkdir(parents=True)
                    (work/'inputs.json').write_text(json.dumps([dict(id=entry+'-'+str(i),procedure='surface_export',inputs=[dict(kind='word',value=v) for v in r['inputs']]) for i,r in enumerate(grouped)])+'\n')
                    cells.append((phase,entry,calls,work,grouped))
        paths=[*tools.values(),*selected,*sorted(bodies.iterdir()),snapshots/'before.vive',
               *[work/'inputs.json' for _,_,_,work,_ in cells]]
        stats={str(p):(p.stat().st_dev,p.stat().st_ino,p.stat().st_size,p.stat().st_mtime_ns) for p in paths}
        identities={str(p):dict(sha256=sha(p),bytes=p.stat().st_size,stat=stats[str(p)]) for p in paths}
        env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PATH=os.environ.get('PATH','')+os.pathsep+str(args.lake.parent))
        def register(p):
            s=p.stat();stats[str(p)]=(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)
        def guard():
            require(git('rev-parse','HEAD')==args.revision,'HEAD changed')
            require(not git('status','--porcelain','--untracked-files=no','--','core','surface/compiler','surface/tools','surface/vive',*blobs),'guarded tracked source changed')
            for p,value in stats.items():
                s=Path(p).stat();require((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)==value,'tool/input changed: '+p)
        def run(label,argv,expected=0):
            guard();command=list(map(str,argv));start=time.monotonic()
            try:
                r=subprocess.run(command,cwd=ROOT/'core',env=env,capture_output=True,text=True,timeout=600)
                row=dict(label=label,argv=command,expected=expected,exit=r.returncode,stdout=r.stdout,stderr=r.stderr,seconds=time.monotonic()-start)
            except subprocess.TimeoutExpired as e:
                def txt(v):return v.decode(errors='replace') if isinstance(v,bytes) else v or ''
                report['child_timeout']=True;report['commands'].append(dict(label=label,argv=command,expected=expected,exit=None,status='timeout',stdout=txt(e.stdout),stderr=txt(e.stderr),seconds=time.monotonic()-start));save();raise
            report['commands'].append(row);save();require(r.returncode==expected,label+': unexpected exit '+str(r.returncode));guard();return r.stdout
        limits=['Min is an additive intentional body/policy change with eight independent literals. Restored max repeats the original histories; before is Source/editor only.',
          'No new editor/compiler implementation presumed; actual CLI performs invalid/stale/restore checks and snapshots come from ACTUAL edited/restored live bytes.',
          'Whole candidate API stays exact; normal rich-context and generated-entry permissions have separate Source-only tests, not new runtime proof.',
          'No actor/order/lifecycle/package/cache/fault/cost/token/performance/native theorem claim. All runtime rows succeed; false sentinel retention is not exercised here.',
          'Declared build-source plus cooperative guards is not clean-room build attestation.']
        plan=dict(revision=args.revision,tools_source_declared=args.tools_source,forecast_revision=args.packet_revision,original_packet=ORIGINAL,
          inputs=identities,input_blobs=blobs,editor_actions=[dict(label=n,argv=list(map(str,a)),expected=e) for n,a,e in actions],
          expected_source_sha256={'before':hashlib.sha256(original).hexdigest(),'min':hashlib.sha256(intended_min).hexdigest(),'restored':hashlib.sha256(original).hexdigest()},
          expected_source_revisions=revisions,expected_api=expected_api,phase_rows=rows,arities=arities,sentinel=_helpers.SENTINEL,canaries=_helpers.CANARIES,
          expected_counts=dict(commands=193,exit0=191,exit2=2,Core_cells=20,Reference_commands=20,Reference_observations=32,native=64,executables=40),limits=limits)
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n');report.update(status='running',revision=args.revision,tools_source_declared=args.tools_source,forecast_revision=args.packet_revision,limits=limits);save()
        for label,argv,status in actions:
            text=run(label,argv,status);record=report['commands'][-1]
            if status==2:
                diagnostic=json.loads(record['stderr']);actual=diagnostic.get('code',diagnostic.get('diagnostic',{}).get('code'))
                require(actual==('S_CONSTANT' if label=='invalid-apply' else 'E_STALE'),label+': wrong refusal category')
            else:
                observed=json.loads(text);report['editor'].append(dict(action=label,observed=observed));save()
                expected_revision=revisions['min'] if label in ('min-apply','fresh-min-inspect') else revisions['original']
                require(observed['revision']==expected_revision and observed['validation']=='surface-check-passed' and observed['core_admission']=='not-run',label+': incorrect checked revision/status')
                if label.endswith('inspect'):require(observed['body']==body['min' if label=='fresh-min-inspect' else 'max'],label+': authored body differs')
                else:require(observed['status']=='applied',label+': edit was not applied')
            wanted=intended_min if label in ('min-apply','stale-restore','fresh-min-inspect') else original
            require(live.read_bytes()==wanted,label+': exact live bytes differ')
            if label in ('min-apply','fresh-restore'):
                phase='min' if label=='min-apply' else 'restored';snapshot=snapshots/(phase+'.vive');snapshot.write_bytes(live.read_bytes());register(snapshot)
                report['snapshots'][phase]=dict(path=str(snapshot),sha256=sha(snapshot),source_revision=blob(snapshot.read_bytes()),captured_after=label,source=str(live));save()
        for phase in rows:
            observed=json.loads(run(phase+'-API',[ROOT/'surface/vive','api',snapshots/(phase+'.vive')]))
            report['apis'][phase]=observed;save();require(exact(observed,expected_api),phase+': full candidate API differs')
        for phase,entry,calls,work,grouped in cells:
            label=phase+'-'+entry+'-'+calls;core=work/'program.vive';c=work/'native.c';arity=arities[entry]
            run(label+'-emit',[ROOT/'surface/vive','emit-core-export',snapshots/(phase+'.vive'),'--entry',entry,'--calls',calls,'--output',core]);register(core)
            run(label+'-Core',[tools['vive'],'check',core])
            observed=json.loads(run(label+'-Reference',[args.lake,'env','lean','--run',observer,core,work/'inputs.json']));require(len(observed)==len(grouped),'incomplete Reference batch')
            for i,(literal,obs) in enumerate(zip(grouped,observed)):
                report['reference'].append(dict(phase=phase,entry=entry,calls=calls,inputs=literal['inputs'],observed=obs));save()
                require(obs['id']==entry+'-'+str(i) and exact({k:obs[k] for k in literal['expected']},literal['expected']),label+': Reference differs')
            c.write_text(run(label+'-nativeC',[tools['nativeC'],'export',core,'surface_export','vive_generic_run']))
            params=(r'uint64_t\s+\w+\s*,\s*'*arity)+r'uint64_t\s*\*\s*\w+'
            require(re.search(r'bool\s+vive_generic_run\s*\(\s*'+params+r'\s*\)\s*\{',c.read_text()),'actual arity0/2 native prototype differs');register(c)
            for opt in ('0','2'):
                binary=work/('native-O'+opt);owned.append(binary)
                run(label+'-cc-O'+opt,[args.cc,'-std=c11','-O'+opt,'-DVIVE_GENERIC_ARITY='+str(arity),'-I',ROOT/'core/runtime',c,host,'-o',binary]);register(binary)
                for literal in grouped:
                    obs=json.loads(run(label+'-O'+opt+'-'+','.join(map(str,literal['inputs'])),[binary,*literal['inputs']]))
                    report['native'].append(dict(phase=phase,entry=entry,calls=calls,opt=opt,inputs=literal['inputs'],observed=obs));save()
                    require(exact(obs,dict(ok=literal['expected']['ok'],words=literal['expected']['words'],raw_words=literal['expected']['words'])),label+': complete NativeJSON differs')
        exits={str(e):sum(r['exit']==e for r in report['commands']) for e in (0,2)}
        require((len(report['commands']),len(report['reference']),len(report['native']),len(owned))==(193,32,64,40) and exits=={'0':191,'2':2},'incomplete phase/status matrix')
        require(live.read_bytes()==original,'live source not restored');guard()
        report.update(status='passed',counts=dict(commands=193,reference=32,native=64,Core_cells=20,executables=40),command_exits=exits,source_restored=True);code=0
    except Exception as e:report.update(status='failed',failure=str(e))
    finally:
        if report.get('child_timeout'):report['retained_after_timeout']=[str(p) for p in owned if p.exists()]
        else:
            for p in owned:
                if p.is_file():
                    s=p.stat();report['retired'].append(dict(path=str(p),bytes=s.st_size,allocated=s.st_blocks*512,sha256=sha(p)));p.unlink()
        save();(out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({k:report.get(k) for k in ('status','failure','counts')}));return code


if __name__=='__main__':raise SystemExit(main())
