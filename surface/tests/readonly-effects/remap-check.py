"""Small readonly resident/generic gate: four admissions,12 scalar Reference observations."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
VISIT='''private proc visit in left:mutslice<word> right:mutslice<word> halt:word ok = err =
  edit.call TARGET left 0 halt ?
  return ok
end
'''


def program(kind):
    generic=kind=='generic'
    header='private fn observe'+('<T>' if generic else '')+'('+('edit ' if kind=='edit' else '')+'item:'+('T' if generic else 'word')+',halt:word)\n'
    callback=header+('  add(item,item,1)\n' if kind in ('edit','forbidden') else '')+'  guard halt == 0\n'
    text=callback+'\n'+VISIT.replace('TARGET','observe<word>' if generic else 'observe')
    for field in ('status','value'):
        text+='''
proc probe_FIELD in val halt:word result?:word ok = result err =
  locals data:buffer<word> item:word status:word
  buffer.init data 1 else init_failed
  set item 17
  buffer.put data item else put_failed
  split.call visit data 1 halt -> accepted refused
accepted:
  set status 1
  jump observe
refused:
  set status 0
observe:
  buffer.take data item else take_failed
  drop data
  set result RESULT
  drop item
  return ok
put_failed:
  drop item
  drop data
  return err
take_failed:
  drop data
init_failed:
  return err
end
'''.replace('FIELD',field).replace('RESULT','status' if field=='status' else 'item')
    return text


CASES=[dict(id='readonly',expected_exit=0,rows=[dict(halt=0,status=1,value=17),dict(halt=1,status=0,value=17)]),
       dict(id='forbidden',expected_exit=1,diagnostic='requires edit',rows=[]),
       dict(id='edit',expected_exit=0,rows=[dict(halt=0,status=1,value=18),dict(halt=1,status=0,value=18)]),
       dict(id='generic',expected_exit=0,rows=[dict(halt=0,status=1,value=17),dict(halt=1,status=0,value=17)])]


def require(value,message):
    if not value:raise ValueError(message)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--revision',required=True)
    parser.add_argument('--tools-source',required=True)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--tools',type=Path,default=ROOT/'core/.lake/build/bin')
    args=parser.parse_args()
    require(args.output.is_absolute(),'absolute fresh output required')
    out=args.output.resolve();require(out!=Path('/tmp') and out.is_relative_to(Path('/tmp')),'new /tmp child required')
    out.mkdir(parents=True,exist_ok=False)
    report=dict(status='preparing',commands=[],reference=[]);code=1
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def git(*a):return subprocess.check_output(['git',*map(str,a)],cwd=ROOT)
    try:
        require(all(re.fullmatch('[0-9a-f]{40}',v) for v in (args.revision,args.tools_source)),'full commit pins required')
        require(git('rev-parse','HEAD').decode().strip()==args.revision,'HEAD differs')
        require(git('cat-file','-t',args.tools_source).strip()==b'commit','available tools source required')
        require(args.lake.is_absolute() and args.lake.is_file() and args.tools.is_absolute(),'absolute prebuilt tools required')
        files=[Path(__file__).resolve(),HERE/'Remap.lean',ROOT/'core/Vive/Core/ScalarInputs.lean',
               ROOT/'core/Vive/Core/IR/Declarations.lean',ROOT/'core/Vive/Core/ExclusiveSlices.lean',
               ROOT/'core/Vive/Core/AdmissionInstances.lean',ROOT/'core/Vive/Core/Check.lean']
        for path in files:
            require(path.read_bytes()==git('show',args.revision+':'+path.relative_to(ROOT).as_posix()),'selected input differs from Git')
        tools=[args.tools/'vive',args.lake,args.lake.parent/'lean']
        stats={p:(p.stat().st_size,p.stat().st_mtime_ns) for p in files+tools}
        env=dict(os.environ,PATH=str(args.lake.parent)+os.pathsep+os.environ.get('PATH',''))
        phases=[];positive=[]
        for case in CASES:
            path=out/(case['id']+'.vive');path.write_text(program(case['id']))
            stats[path]=(path.stat().st_size,path.stat().st_mtime_ns)
            phases.append(dict(id=case['id']+'-admit',argv=[str(args.tools/'vive'),'check',str(path)],expected_exit=case['expected_exit'],diagnostic=case.get('diagnostic')))
            if case['expected_exit']==0:
                positive += [str(path),case['id']]
                for row in case['rows']:
                    for field in ('status','value'):
                        phases.append(dict(id=case['id']+'-'+str(row['halt'])+'-'+field,
                            argv=list(map(str,[args.tools/'vive','run',path,'probe_'+field,row['halt']])),expected_exit=0,
                            expected=dict(status='ok',result=row[field])))
        phases.append(dict(id='actual-and-malformed-remaps',argv=list(map(str,[args.lake,'env','lean','--run',HERE/'Remap.lean',*positive])),expected_exit=0))
        plan=dict(revision=args.revision,tools_source_declared=args.tools_source,cases=CASES,phases=phases,
            sources={c['id']:program(c['id']) for c in CASES},expected_counts=dict(commands=17,refusals=1,Reference=12),
            scope='Four source admission decisions; six source/input combinations over reused halt0/1 stimuli,12 separate status/value replays. Existing grammar only. Pure malformed adapter controls and actual generated resident metadata/concrete word views. No native runtime, new blind histories, host input-memory, performance or theorem claim.')
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n');report.update(status='running',scope=plan['scope'],revision=args.revision,tools_source_declared=args.tools_source)
        report['tools']={str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in tools};save()
        def guard():
            require(git('rev-parse','HEAD').decode().strip()==args.revision,'HEAD changed')
            require(all((p.stat().st_size,p.stat().st_mtime_ns)==v for p,v in stats.items()),'selected input/tool changed')
        for phase in phases:
            guard();started=time.monotonic()
            try:r=subprocess.run(phase['argv'],cwd=ROOT/'core',env=env,capture_output=True,text=True,timeout=60)
            except subprocess.TimeoutExpired as error:
                decode=lambda v:v.decode(errors='replace') if isinstance(v,bytes) else v or ''
                report['commands'].append(dict(**phase,exit=None,status='timeout',stdout=decode(error.stdout),stderr=decode(error.stderr)));save();raise
            report['commands'].append(dict(**phase,exit=r.returncode,stdout=r.stdout,stderr=r.stderr,seconds=time.monotonic()-started));save();guard()
            require(r.returncode==phase['expected_exit'],phase['id']+': unexpected exit '+str(r.returncode))
            if phase.get('diagnostic'):require(phase['diagnostic'] in r.stdout+r.stderr,'unrelated refusal')
            if 'expected' in phase:
                actual=json.loads(r.stdout);report['reference'].append(dict(id=phase['id'],actual=actual));save()
                require(actual==phase['expected'],phase['id']+': literal status/value differs')
            if phase['id']=='actual-and-malformed-remaps':
                metadata=json.loads(r.stdout);report['metadata']=metadata;save()
                require(metadata['status']=='passed' and len(metadata['programs'])==3,'metadata receiver incomplete')
        require(len(report['commands'])==17 and len(report['reference'])==12 and
                sum(row['exit']==1 for row in report['commands'])==1,'matrix incomplete')
        report.update(status='passed',counts=dict(commands=17,refusals=1,Reference=12));code=0
    except Exception as error:report.update(status='failed',failure=str(error))
    save();(out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({k:report.get(k) for k in ('status','failure','counts')}));return code


if __name__=='__main__':raise SystemExit(main())
