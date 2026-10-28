#!/usr/bin/env python3
"""Reproduce the old provider-binding bypass and require current admission refusal."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CORE = ROOT/'core'
BASELINE = 'd552744349c5213f3c9e8eaea4e492d60d73d8bc'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = Path(shutil.which(args.lake) or args.lake).absolute()
    env = {**os.environ, 'PATH': str(lake.parent)+os.pathsep+os.environ['PATH']}
    report = dict(status='running', baseline_surface=BASELINE,
                  core_tools_built_from=args.core_tools_built_from, commands=[], old={}, refusals=[])
    def save(): (out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def state():
        subprocess.run(['git','diff','--exit-code','HEAD','--'],cwd=ROOT,check=True,capture_output=True)
        return subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    def run(name, argv, *, expected=0, artifact=False, environment=env):
        result = subprocess.run(list(map(str,argv)),cwd=CORE,env=environment,
                                text=True,capture_output=True,timeout=180)
        (out/(name+'.stdout')).write_text(result.stdout); (out/(name+'.stderr')).write_text(result.stderr)
        report['commands'].append(dict(label=name,argv=list(map(str,argv)),exit_code=result.returncode,
            stdout='Generated source remains an artifact' if artifact else result.stdout,stderr=result.stderr))
        save(); assert result.returncode==expected,(name,result.stderr[-2000:])
        return result.stdout
    try:
        report['source_start']=state()
        run('core-source', ['git','diff','--exit-code',args.core_tools_built_from,'--','.'])
        old=out/'old'; (old/'surface/compiler').mkdir(parents=True)
        (old/'surface/__init__.py').write_text('')
        files=subprocess.check_output(['git','ls-tree','-r','--name-only',BASELINE,'--','surface/compiler'],cwd=ROOT,text=True).splitlines()
        report['baseline_paths']=files
        for file in files:
            target=old/file; target.parent.mkdir(parents=True,exist_ok=True)
            target.write_bytes(subprocess.check_output(['git','show',BASELINE+':'+file],cwd=ROOT))
        interface=run('interface',[CORE/'.lake/build/bin/declarations',CORE/'std/owned_vector.vive'])
        (out/'interface.json').write_text(interface)
        # Only the historical compiler package is on this subprocess's import path.
        emitter=out/'emit_old.py'
        emitter.write_text('''from pathlib import Path
import json,sys
out=Path(sys.argv[1]);root=Path(sys.argv[2]);source=Path(sys.argv[3])
sys.path.insert(0,str(out/'old'))
from surface.compiler.modules import load
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Emitter
from surface.compiler.shared import emit_shared
for mode in ('inline','shared'):
 folder=out/mode;folder.mkdir()
 checked=load(source,CoreLibrary(root/'core/std/owned_vector.vive',json.loads((out/'interface.json').read_text()),folder))
 text,_=Emitter(checked).program_export('run') if mode=='inline' else emit_shared(checked,'run')
 (folder/'lowered.vive').write_text(text)
''')
        run('old-emit',[sys.executable,emitter,out,ROOT,HERE/'consumer.vive'])
        for mode in ('inline','shared'):
            folder=out/mode;source=folder/'lowered.vive'
            run(mode+'-admit',[CORE/'.lake/build/bin/vive','check',source])
            ref=run(mode+'-reference',[lake,'env','lean','--run',HERE.parent.parent/'vector/Reference.lean',source,'42/-1','7/-1','63/-1'])
            rows=list(map(json.loads,ref.splitlines()))
            assert [r['words'] for r in rows]==[[42],[7],[63]]
            assert all(r['status']=='returned' and r['elements_held']==0 and r['fault'] is None for r in rows)
            (folder/'unit.c').write_text(run(mode+'-export',[CORE/'.lake/build/bin/nativeC','export',source,'surface_export','vive_forged'],artifact=True))
            (folder/'caller.c').write_text('''#include <assert.h>
#include <stdio.h>
#include "unit.c"
int main(void) {
  const uint64_t inputs[] = {42,7,63};
  for (unsigned i=0;i<3;i++) { uint64_t result=999;
    assert(vive_forged(inputs[i], &result)); assert(result==inputs[i]);
    printf("%llu\\n", (unsigned long long)result);
  }
}
''')
            report['old'][mode]=dict(reference=rows,native={})
            for cc in ('gcc','clang'):
                binary=folder/cc
                run(mode+'-'+cc+'-build',[shutil.which(cc),'-std=c11','-O2','-I',CORE/'runtime',folder/'caller.c','-o',binary])
                values=list(map(int,run(mode+'-'+cc,[binary]).splitlines()))
                assert values==[42,7,63];report['old'][mode]['native'][cc]=values
            output=folder/'current.vive';mapping=folder/'current.map.json'
            output.write_text('previous source');mapping.write_text('previous map')
            run(mode+'-refuse',[ROOT/'surface/vive','emit-core-export',HERE/'consumer.vive','--entry','run',
                '--calls',mode,'--core-library',CORE/'std/owned_vector.vive','--lake',lake,'--core-query','compiled',
                '--output',output,'--map',mapping],expected=2)
            diagnostic=json.loads(report['commands'][-1]['stderr'])['diagnostic']
            assert diagnostic['code']=='S_VISIBILITY' and 'only bag may bind' in diagnostic['message']
            assert output.read_text()=='previous source' and mapping.read_text()=='previous map'
            assert report['commands'][-1]['stdout']==''
            report['refusals'].append(dict(mode=mode,diagnostic=diagnostic,outputs_unchanged=True))
        report['source_end']=state();assert report['source_start']==report['source_end']
        report['status']='passed'
    except Exception as error:
        report.update(status='failed',error=str(error));raise
    finally: save()


if __name__=='__main__': main()
