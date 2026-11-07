#!/usr/bin/env python3
"""Nine offline corrupt-receipt controls in normal/-O; no target replay.

Every mutation gets a fresh unchanged-copy positive immediately before it.
Only owned clones are removed after the saved-reader subprocess has exited.
Exact changed bytes and raw reader streams remain in the chosen private output.
"""
import argparse
from copy import deepcopy
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT=next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
AUDIT=ROOT/'surface/tests/pattern-scope-composition/audit.py'


def need(v,m):
    if not v:raise ValueError(m)


def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def mutate(root,name):
    path=root/'report.json';r=json.loads(path.read_bytes());before={path:path.read_bytes()}
    def native():return next(x for x in r['observations'] if x['backend']=='native' and x['actual']['ok'])
    def raw_native(observation):
        # Coherently change raw stdout AND its digest AND normalized observation.
        command=next(x for x in r['commands'] if x['label']==observation['unit']+'-'+observation['mode']+'-1')
        target=root/command['stdout']['path'].removeprefix('$RUN_ROOT/');before[target]=target.read_bytes()
        actual=json.loads(before[target]);return target,command,actual
    if name=='result-and-raw':
        row=native();target,command,actual=raw_native(row)
        actual['words'][1]=8;actual['outputs_after'][1]=8;row['actual']=deepcopy(actual)
        raw=(json.dumps(actual,separators=(',',':'))+'\n').encode();target.write_bytes(raw)
        command['stdout'].update(bytes=len(raw),blob=blob(raw))
    elif name=='error-zero-type':
        row=next(x for x in r['observations'] if x['backend']=='Reference' and x['actual'][0]['words']==[1,0])
        row['actual'][0]['words'][1]=False
    elif name=='cleanup-once':r['cleanup'][0]['removed']=False
    elif name=='event-and-raw':
        row=native();target,command,actual=raw_native(row)
        actual['events'][-1]='close:err:0';row['actual']=deepcopy(actual)
        raw=(json.dumps(actual,separators=(',',':'))+'\n').encode();target.write_bytes(raw)
        command['stdout'].update(bytes=len(raw),blob=blob(raw))
    elif name=='closure-and-raw':
        command=next(x for x in r['commands'] if x['label']=='provider-reader-snapshot')
        target=root/command['stdout']['path'].removeprefix('$RUN_ROOT/');before[target]=target.read_bytes()
        actual=json.loads(before[target]);actual['sources'][0][1]+='\n'
        raw=(json.dumps(actual,separators=(',',':'))+'\n').encode();target.write_bytes(raw)
        command['stdout'].update(bytes=len(raw),blob=blob(raw))
    elif name=='admission':r['admissions'][1]['actual']['diagnostic']['code']='S_LIBRARY'
    elif name=='actor-word-flag':
        command=next(x for x in r['commands'] if '--word' in x['argv'])
        command['argv'].remove('--word');command['launcher_argv'].remove('--word')
    elif name=='history':r['units'][0]['rows'][0]['inputs']=[0]
    elif name=='source-pin':r['source_revision']='bae5e3e6db2268b8f00e66564a53c9bc45af5815'
    else:raise ValueError('unknown fixed control')
    path.write_text(json.dumps(r,separators=(',',':'))+'\n')
    return [(p,b,p.read_bytes()) for p,b in before.items()]


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--artifacts',required=True,type=Path)
    p.add_argument('--first-attempt',required=True,type=Path);p.add_argument('--output',required=True,type=Path)
    a=p.parse_args();out=a.output.absolute()
    need(out.resolve()==out and out.is_relative_to(ROOT/'.local') and not out.exists(),'fresh canonical private output required')
    need(a.artifacts.resolve()==a.artifacts and a.first_attempt.resolve()==a.first_attempt,'canonical original evidence paths')
    audit_bytes=AUDIT.read_bytes()
    out.mkdir(parents=False,mode=0o700);report=dict(status='running-offline-controls',commands=[],witnesses=[],first_failure=None,
        retired_clones=[],auditor=dict(path=AUDIT.relative_to(ROOT).as_posix(),bytes=len(audit_bytes),blob=blob(audit_bytes)))
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def run(label,clone,optimized,positive,cause):
        need(AUDIT.read_bytes()==audit_bytes,'auditor changed during control campaign')
        argv=[sys.executable,*(['-O'] if optimized else []),'-B',str(AUDIT),'--artifacts',str(clone),'--first-attempt',str(a.first_attempt)]
        row=dict(label=label,argv=argv,cwd=str(ROOT),timeout=120,outcome='attempted');report['commands'].append(row);save()
        env={k:v for k,v in os.environ.items() if k!='PYTHONOPTIMIZE'}
        try:done=subprocess.run(argv,cwd=ROOT,capture_output=True,timeout=120,env=env)
        except BaseException as error:
            row['outcome']=type(error).__name__
            for key in ('stdout','stderr'):
                raw=getattr(error,key,b'') or b'';path=out/(label+'.'+key+'.bin');path.write_bytes(raw)
                row[key]=dict(path=path.name,bytes=len(raw),blob=blob(raw))
            save();raise
        for key,raw in [('stdout',done.stdout),('stderr',done.stderr)]:
            path=out/(label+'.'+key+'.bin');path.write_bytes(raw);row[key]=dict(path=path.name,bytes=len(raw),blob=blob(raw))
        row.update(outcome='completed',returncode=done.returncode);save()
        need(AUDIT.read_bytes()==audit_bytes,'auditor changed during control campaign')
        if positive:
            need(done.returncode==0 and not done.stderr,'unchanged-copy positive failed: '+label)
            value=json.loads(done.stdout);need(type(value['reader_python_optimize']) is int and
                value['reader_python_optimize']==int(optimized),'reader mode mismatch')
        else:need(done.returncode!=0 and not done.stdout and cause.encode() in done.stderr,'wrong/missing corruption refusal: '+label)
    controls=[('result-and-raw','native result/error0/events/custody/physical/sentinels'),
              ('error-zero-type','observation records/history order'),('cleanup-once','retirement/custody identity'),
              ('event-and-raw','native result/error0/events/custody/physical/sentinels'),('closure-and-raw','complete closure'),
              ('admission','admission record history'),('actor-word-flag','actor identity/flag'),
              ('history','unit/history/rows identity'),('source-pin','source pin/status/profile')]
    active=None
    try:
        for optimized in (False,True):
            for name,cause in controls:
                label=('optimized' if optimized else 'normal')+'-'+name;active=out/('clone-'+label)
                shutil.copytree(a.artifacts,active,copy_function=shutil.copy2)
                try:
                    run(label+'-positive',active,optimized,True,cause)
                    changes=mutate(active,name);witness=[]
                    for index,(path,before,after) in enumerate(changes):
                        stem=label+'-'+str(index)
                        for suffix,raw in [('before',before),('after',after)]:
                            with (out/(stem+'.'+suffix+'.gz')).open('xb') as f:
                                f.write(gzip.compress(raw,mtime=0))
                        witness.append(dict(path=path.relative_to(active).as_posix(),before=dict(bytes=len(before),blob=blob(before)),
                                            after=dict(bytes=len(after),blob=blob(after)),prefix=stem))
                    report['witnesses'].append(dict(control=label,cause=cause,changed=witness));save()
                    run(label+'-mutation',active,optimized,False,cause)
                finally:
                    # subprocess.run has waited; no target/native outputs were created.
                    need(active.parent==out and active.name.startswith('clone-') and not active.is_symlink(),'unowned clone')
                    shutil.rmtree(active);report['retired_clones'].append(active.name);save();active=None
        need(len(report['commands'])==36 and len(report['witnesses'])==18,'incomplete nine-control/two-mode matrix')
        report['status']='passed-nine-offline-corruptions-each-mode';save();print(report['status']);return 0
    except BaseException as error:
        report.update(status='failed-offline-controls',first_failure=dict(type=type(error).__name__,message=str(error)));save();raise


if __name__=='__main__':raise SystemExit(main())
